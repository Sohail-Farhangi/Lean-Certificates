module

public import PCoeff.RankProbe

/-! # Departing and arriving ranks have the same local coordinate -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


theorem chart (hp : p.Valid) (hx : ∀ i, 0 < x i) (hf : follows p x U a b)
    (hu : u ∈ Icc 0 (x i)) :
    ∃ g : ℝ, rank (p.iet x) U.length a (position p.top x i+u) = position p.top (vector U) i + g ∧
      rank (p.iet x) U.length (p.iet x a) (position p.bottom x i+u) =
        position p.bottom (vector U) i + g ∧ (u=0 → g=0) ∧ (u=x i → g=vector U i) := by
  induction U generalizing a with
  | nil =>
    have hz : vector ([] : List (Fin k)) = 0 := by ext; simp [vector,visits]
    have he (A : List (Fin k)) : position A 0 i = 0 := (readFlag A i).map_zero
    exact ⟨0,by simp [hz,he,rank]⟩
  | cons j U ih =>
    rw [follows] at hf
    obtain ⟨g,hg,hg',hl,hr⟩ := ih hf.2
    have h₁ := branch_probe hp.1 (fun j ↦ (hp.2.2 j).1) hx hf.1 hu
    have h₂ := branch_probe hp.2.1 (fun j ↦ (hp.2.2 j).2) hx (arrives hp hx hf.1) hu
    refine ⟨(if j=i then probe u (a-position p.top x i) else 0) + g,?_⟩
    rw [List.length_cons,rank_succ,rank_succ,h₁,h₂,hg,hg',cons_vector j U,
      position_add,position_add,Pi.add_apply]
    have he : (if j=i then probe u (p.iet x a-position p.bottom x i) else 0) =
        if j=i then probe u (a-position p.top x i) else 0 := by
      split
      · next h =>
        subst j
        rw [hp.iet_apply hx hf.1,show a+(position p.bottom x i-position p.top x i)-
          position p.bottom x i = a-position p.top x i by ring]
      · rfl
    rw [he]
    refine ⟨by ring,by ring,?_,?_⟩
    · intro h
      rw [hl h,h,add_zero]
      split
      · next e => subst j; exact ite_eq_right (sub_nonneg.mpr hf.1.1).not_gt
      · rfl
    intro h
    rw [hr h,h,Traverse.Region.vector_one]
    by_cases e : j=i
    · subst j
      rw [ite_eq_left rfl,Pi.single_eq_same,probe,ite_eq_left]
      linarith only [show a < position p.top x i+x i from hf.1.2]
    rw [ite_eq_right e,Pi.single_eq_of_ne (Ne.symm e)]

end RankBand

end PMix.Fixed
