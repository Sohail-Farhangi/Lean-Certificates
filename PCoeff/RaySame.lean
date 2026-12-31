module

public import PCoeff.RayEntry
public import PCoeff.RaySegment

/-! # On a bounded return at most one separated fan signal occurs -/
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
open Mosaic Thread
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

namespace Anchor
variable (h : Anchor p)

open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))} {D : Port p E J h.chart.val}


theorem same_time (g : Anchor p)
    (D : Port p E J h.chart.val) (P : Port p E J g.chart.val)
    (K : Return.Cut p E J) (hs : Standard p) (hk : 3 ≤ k) (hu : u ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ inlet p E) (ha : (x,z) ∈ D.event (h.lower δ Q u))
    (hb : (x,z) ∈ P.event (g.lower δ Q u)) (he : D.block = P.block)
    (hl : D.start.length ≤ P.start.length)
    (ht : Speed.length (spell P.block) ≤ Hazard.rangeAt Q u) :
    D.start = P.start ∧ h = g := by
  have hh : P.start ++ P.rest = D.start ++ D.rest := by rw [← P.form,← D.form,he]
  obtain ⟨v,hv,_⟩ := cancel_long hh hl
  have hd := h.raw_signal D K hs hk hu hz ha
  have hp := g.raw_signal P K hs hk hu hz hb
  have hm := Port.walk_across hv
  have hw := Port.front_across K hv he ha.1
  have hr := g.initial hm (D.left.valid hs.1) (Port.rear_across K hs hv hz) hb.2
  have hv' : v = [] := by
    by_contra hn
    exact (signal_apart hm hw hn hu.1 hd hp hr).not_ge
      ((h.segment_le g D P hv).trans ht)
  rw [hv',List.append_nil] at hv
  rw [hv] at hp
  exact ⟨hv.symm,h.ext g (D.left.unique P.left (congrArg (List.map Arrow.side) hv.symm)).2 (h.winner_eq g hd hp)⟩

end Anchor

end Strand

end Hinge

end Prism
end PMix.Fixed
