module

public import PCoeff.ThreadBlock
public import PCoeff.ThreadSilent

/-! # Bringing two positive terminal blocks face to face -/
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

variable {v : Fin k → ℝ}

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}


theorem Pair.front (hc : Pair p C) (hp : p.Valid) (hs : Simple p)
    (hz : ∀ o, 0 < height p z o) (hm : Ink.Meets p (size C)) :
    ∃ q i j, Reach p q ∧ Pair q C ∧ Ends q i j ∧ i ≠ j ∧ C i ≠ [] ∧ C j ≠ [] := by
  obtain ⟨i,A,hi,he⟩ := hm
  have hn : C i ≠ [] := fun h ↦ hi ((size_zero _).mpr h)
  rcases he with ht|hb
  · obtain ⟨j,hj,hl⟩ := tail (hp.2.2 i).2 hn
    have hij : i ≠ j := by
      rintro rfl
      exact hc.not_common hp hs hz (Or.inl ht) ⟨A,[],ht,by simp⟩ hl hi
    have ho : p = orient .top (A++[i]) p.bottom := by cases p; exact congrArg₂ Rows.mk ht rfl
    obtain ⟨q,hq,ha,he⟩ := hc.advance hp ho hn hij hl
    exact ⟨q,i,j,hq,ha,he,hij,hn,hj⟩
  obtain ⟨j,hj,hl⟩ := tail (hp.2.2 i).1 hn
  have hij : i ≠ j := by
    rintro rfl
    exact hc.not_common hp hs hz (Or.inr hb) hl ⟨A,[],hb,by simp⟩ hi
  have ho : p = orient .bottom (A++[i]) p.top := by cases p; exact congrArg₂ Rows.mk rfl hb
  obtain ⟨q,hq,ha,he⟩ := hc.advance hp ho hn hij hl
  exact ⟨q,i,j,hq,ha,he,hij,hn,hj⟩

end Thread

end Hinge

end Prism
end PMix.Fixed
