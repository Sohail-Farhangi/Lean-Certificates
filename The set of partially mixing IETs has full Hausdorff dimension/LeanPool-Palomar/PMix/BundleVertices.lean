module

public import PMix.BundleBase

/-! # The marked vertex heights depend continuously on the roofs -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Figure
open PMix.Rauzy PMix.Sectors PMix.RoofMap Set MeasureTheory Filter
open scoped Matrix Topology Fin.CommRing
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

variable {k : ℕ} {r : Fin k → ℝ} {a : ℕ → ℝ}
open Vertices

theorem vertex_alt (hv : Vertices r a) {m : ℕ} (hm : m ≤ k) :
    a m = alt r m + if Even m then 0 else a k := by
  induction m with
  | zero => simp [hv.zero,alt]
  | succ m ih =>
    have h := hv.roof ⟨m,hm⟩
    change r ⟨m,hm⟩ = a m + a (m+1) - a k at h
    simp only [alt,dite_eq_left (show m < k from hm),Nat.even_add_one]
    specialize ih (by omega)
    by_cases he : Even m <;> simp [he] at ih ⊢ <;> linarith

theorem vertex_eq (hv : Vertices r a) (hk : Even k) {m : ℕ} (hm : m ≤ k) :
    a m = zipper r m := by
  have he := vertex_alt hv (le_refl k)
  rw [ite_eq_left hk,add_zero] at he
  rw [vertex_alt hv hm,he,zipper]

theorem alt_cont (m : ℕ) : Continuous (fun r : Fin k → ℝ ↦ alt r m) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    by_cases h : m < k
    · simp only [alt,dite_eq_left h]
      exact (continuous_apply _).sub ih
    simp [alt,h,continuous_const]

theorem zipper_cont (m : ℕ) : Continuous (fun r : Fin k → ℝ ↦ zipper r m) := by
  by_cases h : Even m
  · simp only [zipper,ite_eq_left h,add_zero]
    exact alt_cont m
  simp only [zipper,ite_eq_right h]
  exact (alt_cont m).add (alt_cont k)

namespace Canopy
variable [NeZero n] (M : Canopy Ω n)

theorem lows (i : Fin n) : Measurable (fun u ↦ (M.gear u).board.low i) := by
  have he (u) : (M.gear u).board.low i = zipper (M.r u) (lower i).val := by
    apply vertex_eq (M.gear u).vert _ (lower i).isLt.le
    exact (M.gear u).odd.add_one
  simp only [he]
  exact (zipper_cont _).measurable.comp M.mr

end Canopy
end PMix.Reversal.Figure
