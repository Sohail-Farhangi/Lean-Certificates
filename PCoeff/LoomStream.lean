module

public import PCoeff.LoomPrefix

/-! # Processing a finite set of changes in increasing order -/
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


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open Prism.Hinge.Strand Matrix
variable {P W : List (Fin k)}

namespace PrismPair
variable {L J : ℝ}

open scoped Classical
variable {P Q : Span} {D E R : Finset Span}

namespace Loom
variable {A B C F G : Finset ℝ} {q q' o o' : ℝ → ℝ} {ξ η : ℝ → List ℝ}
  {X Y Z H : List ℝ}


def Stream (A : Finset ℝ) (f : ℝ → List ℝ → List ℝ) (ξ : ℝ → List ℝ) :=
  (∀ t, (∀ x ∈ A, t ≤ x) → ξ t = []) ∧
  ∀ t u, t < u → Gap A t u → ξ u = if t ∈ A then f t (ξ t) else ξ t

theorem stream (A : Finset ℝ) (f : ℝ → List ℝ → List ℝ) :
    ∃ ξ, Stream A f ξ := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : A.Nonempty
    · obtain ⟨a,ha,hmax⟩ := A.exists_max_image id h
      obtain ⟨ξ,h₀,h₁⟩ := ih (A.erase a) (Finset.erase_ssubset ha)
      refine ⟨fun y ↦ if a < y then f a (ξ a) else ξ y,?_,?_⟩
      · intro t ht
        dsimp only
        rw [ite_eq_right (ht a ha).not_gt]
        exact h₀ t (fun x hx ↦ ht x (Finset.mem_of_mem_erase hx))
      intro t u ht hg
      dsimp only
      by_cases htu : u ≤ a
      · have hn := ht.trans_le htu
        rw [ite_eq_right htu.not_gt,ite_eq_right hn.not_gt,h₁ t u ht
          (hg.subset (Finset.erase_subset _ _))]
        by_cases he : t ∈ A
        · rw [ite_eq_left (Finset.mem_erase.mpr ⟨hn.ne,he⟩),ite_eq_left he]
        rw [ite_eq_right (show t ∉ A.erase a from fun hx ↦ he (Finset.mem_of_mem_erase hx)),
          ite_eq_right he]
      have hu := lt_of_not_ge htu
      have hh : a ≤ t := le_of_not_gt (fun h ↦ htu (hg a ha h))
      rw [ite_eq_left hu]
      rcases hh.eq_or_lt with rfl|hh
      · simp [ha]
      have hn : t ∉ A := fun hv ↦ hh.not_ge (hmax t hv)
      rw [ite_eq_right hn,ite_eq_left hh]
    exact ⟨fun _ ↦ [],fun _ _ ↦ rfl,fun t _ _ _ ↦
      (ite_eq_right (show t ∉ A from fun ht ↦ h ⟨t,ht⟩)).symm⟩

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
