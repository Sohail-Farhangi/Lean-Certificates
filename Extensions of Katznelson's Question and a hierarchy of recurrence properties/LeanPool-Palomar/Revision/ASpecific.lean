module
public import Revision.ALemma

/-! The actual times of Section 19 satisfy (21.1),(21.2); V i here corresponds to r = i+1. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace

open ZeroCase Sampler
variable {X : Set Ω} (C : ZeroCase.Record X)

def returns (_C : ZeroCase.Record X) : Times := fun i =>
  {v | (i:ℤ)+1 ≤ v ∧ ∀ x : X, ∀ j : ℤ, dist (x.val (j+v)) (x.val j) < err (i+3)}

theorem windows : Windows (returns C) where
  anti := by
    intro i j hij u hu
    refine ⟨by have := hu.1; omega,fun x t => (hu.2 x t).trans_le ?_⟩
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  pos i v hv := by have := hv.1; omega
  plus i v hv w hw := by
    refine ⟨by have := hv.1; have := hw.1; omega,fun x j => ?_⟩
    refine (dist_triangle _ (x.val (j+v)) _).trans_lt ?_
    rw [← add_assoc]
    refine (add_lt_add (hw.2 x (j+v)) (hv.2 x j)).trans_le ?_
    rw [show i+1+3=i+3+1 by omega,err,pow_succ,err]
    linarith
  turn t := by
    choose d hd he using fun i => C.simple (i+2) t
    refine ⟨fun i => (d i:ℤ)-1,fun i => ?_,?_⟩
    · have := C.late _ _ (hd i)
      exact ⟨by dsimp; omega,fun x j => C.coord _ _ (hd i) x j⟩
    simp only [sub_add_cancel,natCast_zsmul]
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [dist_zero_right]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (err_small.comp (tendsto_add_atTop_nat 3)) (fun _ => norm_nonneg _) (fun i => (he i).le)

theorem inside {i : ℕ} {v : ℤ} (hv : v ∈ returns C i) :
    (1+v).toNat ∈ C.S ∧ (i:ℤ)+2 ≤ 1+v := by
  have h := hv.1
  refine ⟨⟨by omega,fun x hx => ?_⟩,by omega⟩
  rw [Int.toNat_of_nonneg (by omega)]
  exact (hv.2 ⟨x,hx⟩ 1).trans_le ((pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (by omega : 2 ≤ i+3)).trans (by norm_num))

end Katznelson.Lifting.Averaging
end
