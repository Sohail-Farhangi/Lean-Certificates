module
public import Revision.AWCauchy

/-! All bounded complex polynomial tests reduce to normalized disk signals with constant columns. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Weight Degree Clock
open scoped ComplexConjugate
namespace Walsh
variable {Z : Process} {M : Mean Key}

theorem single (f : Signal Z) : ∃ (r : ℝ) (a : Disk Z), ∀ y, f y = r • a y := by
  obtain ⟨c,hc⟩ := f.bound
  let r := max 1 c
  have hr : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
  have h (y : Z.Y) : ‖r⁻¹ • f y‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact (inv_mul_le_iff₀ hr).mpr (by rw [mul_one]; exact (hc y).trans (le_max_right _ _))
  exact ⟨r,⟨fun y => r⁻¹ • f y,(measurable_const (a:=r⁻¹)).smul f.meas,h⟩,
    fun _ => (smul_inv_smul₀ hr.ne' _).symm⟩

theorem inputs (w : Word Z) :
    ∃ (l : Track Z) (d : ℕ) (r : ℝ), (∀ u ∈ l, ∀ k, (u.1 k).natDegree ≤ d) ∧
      ∀ n x y, Word.raw w n y = r • evaluate l n x y := by
  induction w with
  | nil =>
    exact ⟨[],0,1,by simp,fun _ _ _ => (one_smul ℝ (1:ℂ)).symm⟩
  | cons a w ih =>
    obtain ⟨p,f⟩ := a
    obtain ⟨l,d,r,h,he⟩ := ih
    obtain ⟨s,b,hb⟩ := single f
    refine ⟨(fun _ => p,fun _ => b)::l,max p.natDegree d,s*r,?_,?_⟩
    · intro u hu k
      rcases List.mem_cons.mp hu with rfl|hu
      · exact le_max_left _ _
      exact (h _ hu _).trans (le_max_right _ _)
    intro n x y
    rw [Word.raw_cons,start_pair,Pi.mul_apply,Disk.mul_apply,he n x]
    change f (Z.R _ _) * _ = _ • (b (Z.R _ _) * _)
    rw [hb,smul_mul_assoc,mul_smul_comm,mul_smul]

theorem scaled (w : Word Z) :
    ∃ (l : Track Z) (d : ℕ) (r : ℝ), (∀ u ∈ l, ∀ k, (u.1 k).natDegree ≤ d) ∧
      ∀ n x, w.x n = r • (evaluate l n x).vec := by
  obtain ⟨l,d,r,h,he⟩ := inputs w
  refine ⟨l,d,r,h,fun n x => ?_⟩
  apply Lp.ext
  apply (Word.raw w n).ae.trans
  symm
  apply (Lp.coeFn_smul _ _).trans
  filter_upwards [(evaluate l n x).rep] with y hy
  rw [Pi.smul_apply,hy,he n x y]

end Walsh

end Katznelson.Lifting.Averaging
end
