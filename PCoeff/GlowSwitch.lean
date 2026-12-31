module

public import PCoeff.GlowPass

/-! # Switching winners across a partition -/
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


namespace Glow
variable {N₀ : ℕ}


variable {r : Rows (Fin k)} {U₀ : Set (Fin k)}

def Closed (l : List (Arrow (Fin k))) (U₀ : Set (Fin k)) :=
  ∀ a ∈ l, a.winner ∈ U₀ → a.loser ∈ U₀

theorem persist (h : Walk p l q) (hs : Closed l U₀)
    (ht : Ends p i j) (hi : i ∉ U₀) : ∀ a ∈ l, a.winner ∉ U₀ := by
  induction h generalizing i j with
  | nil => simp
  | @cons p r q e l he h ih =>
    have hw : e.winner ∉ U₀ := by
      intro hh
      rcases he.ends.eq_or_swap ht with h'|h'
      · exact hi (h'.1 ▸ hh)
      exact hi (h'.2 ▸ hs e List.mem_cons_self hh)
    obtain ⟨m,_,hm⟩ := he.carries
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hw
    exact ih (fun a h ↦ hs a (List.mem_cons_of_mem _ h)) hm hw a ha

theorem switch (h : Walk p M q) (h' : Walk q N r) (hw : Widths M x y)
    (hw' : Widths N y Y) (hi : i ∉ U₀) (hj : j ∈ U₀)
    (ha : y i < x i) (hb : Y j < y j) : ¬Closed (M++N) U₀ := by
  intro hs
  obtain ⟨a,ha',h₁⟩ := winner hw ha
  obtain ⟨b,hb',h₂⟩ := winner hw' hb
  obtain ⟨L,V,rfl⟩ := List.append_of_mem ha'
  rw [List.append_assoc,List.cons_append] at hs
  have hh : Walk p (L ++ a :: (V++N)) r := by
    simpa only [List.append_assoc,List.cons_append] using h.append h'
  suffices ∀ p, Walk p (L ++ a :: (V++N)) r → Closed (L ++ a :: (V++N)) U₀ → False
    from this _ hh hs
  clear h hw hs hh ha'
  induction L with
  | nil =>
    intro p h hc
    cases h with
    | cons he h =>
      obtain ⟨m,_,hm⟩ := he.carries
      have ht := persist h (fun c hc' ↦ hc c (List.mem_cons_of_mem _ hc')) hm
        (show a.winner ∉ U₀ by rwa [h₁])
      exact ht b (List.mem_append_right _ hb') (h₂.symm ▸ hj)
  | cons e L ih =>
    intro p h hc
    cases h with
    | cons he h => exact ih _ h (fun c hc' ↦ hc c (List.mem_cons_of_mem _ hc'))

end Glow
end Gate
end Strand
end Hinge
end Prism
end PMix.Fixed
