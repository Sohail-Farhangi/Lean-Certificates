module

public import PCoeff.Thread

/-! # Locating the last nonempty color block -/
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


def Tail (A : List (Fin k)) (C : Fin k → List Bool) (i : Fin k) :=
  ∃ U V, A = U ++ i :: V ∧ ∀ o ∈ V, C o = []

theorem tail (hi : i ∈ A) (h : C i ≠ []) : ∃ j, C j ≠ [] ∧ Tail A C j := by
  induction A using List.reverseRecOn with
  | nil => simp at hi
  | append_singleton A j ih =>
    by_cases hj : C j = []
    · have hi' : i ∈ A := by
        rcases List.mem_append.mp hi with hh|hh
        · exact hh
        obtain rfl := List.mem_singleton.mp hh
        contradiction
      obtain ⟨o,ho,U,V,hA,hv⟩ := ih hi'
      refine ⟨o,ho,U,V++[j],by simp [hA],?_⟩
      intro a ha
      rcases List.mem_append.mp ha with hh|hh
      · exact hv _ hh
      obtain rfl := List.mem_singleton.mp hh
      exact hj
    exact ⟨j,hj,A,[],rfl,by simp⟩

theorem Tail.suffix (h : Tail A C i) : ∃ L, A.flatMap C = L ++ C i := by
  obtain ⟨U,V,rfl,hV⟩ := h
  exact ⟨U.flatMap C,by simp [List.flatMap_eq_nil_iff.mpr hV]⟩

theorem Tail.shrink (h : Tail A C i) (hd : ∀ j, C j = [] → D j = []) :
    Tail A D i := by
  obtain ⟨U,V,hU,hV⟩ := h
  exact ⟨U,V,hU,fun o ho ↦ hd o (hV o ho)⟩

end Thread

end Hinge

end Prism
end PMix.Fixed
