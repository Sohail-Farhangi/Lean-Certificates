module

public import PCoeff.RimeSlice

/-! # Combining the admissible plans for a narrow gap -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Dusk
variable {D b₁ : ℝ}

open Plume
variable {P : Plan k} {η K : ℝ} {F : ℝ → Set (Joint k)}


namespace Rime
variable {N₀ : ℕ}




theorem fading_cover (L : End q i B C)
    (ho : (interior (cone q)).Nonempty) (ha : 0 < a) (hK : 1 ≤ K)
    (N₀ : ℕ) (H : Finset (Plan k))
    (h : ∀ u, F u ⊆ bad q i C N₀ u)
    (hs : ∀ u, 0 < u → ∀ y ∈ F u, y ∈ Dock.region q (Cavity.compacted q i (a*u)) (readWidth i) ∨
      ∃ P ∈ H, P.win = i ∧ P.main ∈ C ∧ y ∈ Axis.cap P q K u) : Fades F := by
  induction H using Finset.induction_on generalizing F with
  | empty =>
    exact fading_small L.valid ho ha (i:=i) fun u hu y hy ↦
      (hs u hu y hy).resolve_right (by simp)
  | @insert P H _ ih =>
    by_cases hi : P.win = i ∧ P.main ∈ C
    · obtain ⟨rfl,hi⟩ := hi
      refine Fades.cover (fading_slice L hi ho hK N₀)
        (ih (F:=fun u ↦ F u \ Axis.cap P q K u) (fun u _ h' ↦ h u h'.1) ?_) ?_
      · rintro u hu y ⟨hy,hp'⟩
        rcases hs u hu y hy with he|⟨Q,hq,hw,hC,hv⟩
        · exact Or.inl he
        rcases Finset.mem_insert.mp hq with rfl|hq
        · exact (hp' hv).elim
        exact Or.inr ⟨Q,hq,hw,hC,hv⟩
      intro u _ y hy
      by_cases hc : y ∈ Axis.cap P q K u
      · exact Or.inl ⟨h u hy,hc⟩
      exact Or.inr ⟨hy,hc⟩
    apply ih h
    intro u hu y hy
    rcases hs u hu y hy with he|⟨Q,hq,hw,hC,hv⟩
    · exact Or.inl he
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact (hi ⟨hw,hC⟩).elim
    exact Or.inr ⟨Q,hq,hw,hC,hv⟩



end Rime
end Gate
end Strand
end Hinge
end Prism
end PMix.Fixed
