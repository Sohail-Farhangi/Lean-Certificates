module

public import PCoeff.GlowRoom

/-! # Excluding crowded and insufficiently narrow charts -/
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


def shadow (p q : Rows (Fin k)) (w : Fin k) (C : List (Fin k)) (N₀ : ℕ) (u : ℝ) :=
  {a : Joint k | a ∈ Axis.key q w C u ∧ ¬Roomy p w N₀ u a.1}

theorem shadow_event (p : Rows (Fin k)) (he : End q w B C) (N₀ : ℕ) (u : ℝ) :
    Dock.Event (shadow p q w C N₀ u) := by
  have hk := Axis.key_event he u
  constructor
  · exact hk.meas.inter ((meas p w N₀ u).preimage measurable_fst).compl
  intro x z s t hs ht
  exact and_congr (hk.scale s t hs ht) (not_congr (scale_iff hs))

def bad (p q : Rows (Fin k)) (w : Fin k) (C : List (Fin k)) (N₀ : ℕ) :=
  Axis.strip q w (shadow p q w C N₀)

end Glow
end Gate
end Strand
end Hinge
end Prism
end PMix.Fixed
