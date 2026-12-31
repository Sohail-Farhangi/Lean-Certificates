module

public import PCoeff.GateSlice

/-! # The finite profile cover keeps its distinguished winner -/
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


theorem fading_small (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (ha : 0 < a) (h : ∀ u, 0 < u →
      F u ⊆ Dock.region p (Cavity.compacted p i (a*u)) (readWidth i)) : Fades F := by
  obtain ⟨R,hr,hb⟩ := Cavity.small_bound hp ho i ha
  have ht (u) (hu : u ∈ Ioc (0:ℝ) 1) : volume (F u) ≤ ENNReal.ofReal (R*u^(k-1)) :=
    (measure_mono (h u hu.1)).trans (hb u hu)
  refine ⟨fun u hu ↦ ((ht u ⟨hu.1,hu.2.le⟩).trans_lt ENNReal.ofReal_lt_top).ne,
    decay F 1 (by simp) hr ?_⟩
  intro u hu; simpa using ht u hu


theorem fading_cover (p : Rows (Fin k)) (L : End q i B C)
    (ho : (interior (cone q)).Nonempty) (ha : 0 < a) (hK : 1 ≤ K)
    (hδ : 0 < δ) (hQ : 0 < Q) (H : Finset (Plan k))
    (h : ∀ u, F u ⊆ excluded p q i C δ Q u)
    (hs : ∀ u, 0 < u → ∀ y ∈ F u, y ∈ Dock.region q (Cavity.compacted q i (a*u)) (readWidth i) ∨
      ∃ P ∈ H, P.win = i ∧ y ∈ Axis.cap P q K u) : Fades F := by
  induction H using Finset.induction_on generalizing F with
  | empty =>
    exact fading_small L.valid ho ha (i:=i) fun u hu y hy ↦
      (hs u hu y hy).resolve_right (by simp)
  | @insert P H _ ih =>
    by_cases hi : P.win = i
    · subst i
      refine Fades.cover (fading_slice p L ho hK hδ hQ)
        (ih (F:=fun u ↦ F u \ Axis.cap P q K u) (fun u _ h' ↦ h u h'.1) ?_) ?_
      · rintro u hu y ⟨hy,hp'⟩
        rcases hs u hu y hy with he|⟨Q,hq,hw,hv⟩
        · exact Or.inl he
        rcases Finset.mem_insert.mp hq with rfl|hq
        · exact (hp' hv).elim
        exact Or.inr ⟨Q,hq,hw,hv⟩
      intro u _ y hy
      by_cases hc : y ∈ Axis.cap P q K u
      · exact Or.inl ⟨h u hy,hc⟩
      exact Or.inr ⟨hy,hc⟩
    apply ih h
    intro u hu y hy
    rcases hs u hu y hy with he|⟨Q,hq,hw,hv⟩
    · exact Or.inl he
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact (hi hw).elim
    exact Or.inr ⟨Q,hq,hw,hv⟩

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
