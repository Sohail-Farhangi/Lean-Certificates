module

public import PCoeff.HingeSeed

/-! # Perturbing a two-dimensional direction into the interior -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

open Radial
variable {u δ : ℝ}


theorem Loop.seed_point (L : Loop p i w) (j : Fin k) :
    ∃ d, 0 < d ∧ ∃ z ∈ cone p, z ∈ seed p i j w d := by
  let v := select i w (fun m ↦ if m = i then (2:ℝ) else -1)
  have hi : v i = 2 := by simp [v,select]
  have hw : v w = -1 := by simp [v,select,L.ne.symm]
  have hh : select i w v = v := by
    ext m; unfold v select; split <;> rfl
  have hm := sum_select L.ne v
  rw [hh,hi,hw] at hm
  have hc : v ∈ cone p := by
    rw [← hh]
    exact in_cone L (by linarith only [hi]) (by linarith only [hw])

  have h₀ : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h₁ := h₀.mul_const (total p v)
  have h₂ := h₀.mul_const |v j|
  rw [zero_mul] at h₁ h₂
  obtain ⟨s,hs,hb,ht⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    ((h₁.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
      (h₂.eventually (gt_mem_nhds zero_lt_one)))).exists
  change 0 < s at hs
  refine ⟨s,hs,s • v,cone_smul hc hs.le,?_⟩
  have hv : select i w (s • v) = s • v := by
    conv_rhs => rw [← hh]
    funext m
    by_cases h : m ∈ ({i,w} : Finset (Fin k)) <;> simp only [select,h,ite_true,ite_false,
      Pi.smul_apply,smul_eq_mul,mul_zero]
  simp only [seed,mem_ofPred_eq,hv,map_smul,Pi.smul_apply,smul_eq_mul,hi,hw,abs_mul,
    abs_of_pos hs,← Finset.mul_sum,hm]
  exact ⟨by linarith,by linarith,by linarith,by linarith,ht,hb,hb⟩

theorem Loop.nursery_pos (L : Loop p i w) (j : Fin k) (hn : (interior (cone p)).Nonempty) :
    ∃ d, 0 < d ∧ 0 < volume (nursery p i j w d) := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨d,hd,z,hz,he⟩ := L.seed_point j
  have h : Tendsto (fun s : ℝ ↦ s • x + z) (𝓝[>] 0) (𝓝 z) := by
    simpa using ((show Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).smul
      (tendsto_const_nhds (x:=x))).add_const z
  obtain ⟨s,hs,h'⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and (h.eventually ((seed_open ..).mem_nhds he))).exists
  exact ⟨d,hd,(nursery_open ..).measure_pos volume ⟨_,inside_plus (inside_smul hx hs) hz,h'⟩⟩

end Hinge

end Prism
end PMix.Fixed
