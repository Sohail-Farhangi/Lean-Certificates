module
public import Revision.YDTower
public import Revision.AYCount

/-! One positive translated configuration supplies many configurations by centering the entire family there. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Positive
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight Joining Hull Drive

variable {Z : Process} {A : Set Z.Y} {F : List Poly}

theorem many (hz : FinitePattern.Strong Z) {b : ℤ} (hb : Z.Pos (events Z A F b)) :
    ∃ L : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℤ, ∃ k : ℕ, 0 < k ∧ k ≤ L ∧
      δ ≤ Z.μ.real (events Z A F (b+k*n)) := by
  let d : Poly → Poly := fun p => taylor b p - C (p.eval b)
  let E := events Z A F b
  have he : ∀ p ∈ d '' {p | p ∈ F}, p.eval 0 = 0 := by
    rintro _ ⟨p,_,rfl⟩
    simp [d,taylor_eval]
  obtain ⟨L,δ,hδ,h⟩ := hz E hb _ ((List.finite_toSet F).image d) he
  obtain ⟨_,_,_,hfin⟩ := h 0
  refine ⟨L,δ.toReal,ENNReal.toReal_pos hδ.ne' (ne_top_of_le_ne_top (measure_ne_top _ _) hfin),
     fun n => ?_⟩
  obtain ⟨k,hk,hl,ht⟩ := h n
  refine ⟨k,hk,hl,ENNReal.toReal_mono (measure_ne_top _ _) (ht.trans (measure_mono ?_))⟩
  intro z hz'
  refine ⟨hz'.1.1,fun p hp => ?_⟩
  have hx := (hz'.2 _ ⟨p,hp,rfl⟩).2 p hp
  rw [← Z.add,show p.eval b + (d p).eval (k*n) = p.eval (b+k*n) by
    unfold d; rw [eval_sub,taylor_eval,eval_C,add_comm b]; abel] at hx
  exact hx


end Katznelson.Lifting.Averaging.Positive
end
