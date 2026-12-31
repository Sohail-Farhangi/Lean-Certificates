module

public import PCoeff.GateRegular
public import PCoeff.RaySame

/-! # A regular visit forces the next visit far away -/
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

namespace Site
variable (h : Site p)

variable {D : Port p E J h.chart.val}


open Dusk

theorem signal (ha : (x,z) ∈ h.lower δ Q u) :
    ClearStart h.chart.val x h.w (Hazard.rangeAt Q u) (Hazard.thin u) (speedAt u) := by
  have hw : CleanWidths h.chart.val h.w (speedAt u) (Hazard.thin u) x := ha.2.2.1
  have hc : Calm h.chart.val (Hazard.rangeAt Q u) (Hazard.thin u) x := ha.2.2.2
  exact ⟨h.last,hw.2.1,hw.2.2.1,fun r hr ↦ hc ⟨r,hr⟩⟩

theorem segment_le (g : Site p) (D : Port p E J h.chart.val)
    (P : Port p E J g.chart.val) (he : P.start = D.start ++ l) :
    Speed.length l ≤ Speed.length (spell P.block) := by
  rw [P.form]
  apply le_trans _ (Speed.length_mono _ _)
  have hl := Port.walk_across he
  rw [he]
  exact Anchor.suffix_le hl _

theorem same_time (g : Site p)
    (D : Port p E J h.chart.val) (P : Port p E J g.chart.val)
    (K : Return.Cut p E J) (hs : Standard p) (_hk : 3 ≤ k) (hu : u ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ inlet p E) (ha : (x,z) ∈ D.event (h.lower δ Q u))
    (hb : (x,z) ∈ P.event (g.lower δ Q u)) (he : D.block = P.block)
    (hl : D.start.length ≤ P.start.length)
    (ht : Speed.length (spell P.block) ≤ Hazard.rangeAt Q u) :
    D.start = P.start ∧ h = g := by
  have hh : P.start ++ P.rest = D.start ++ D.rest := by rw [← P.form,← D.form,he]
  obtain ⟨v,hv,_⟩ := cancel_long hh hl
  have hd := h.signal (x:=undo D.start x) (z:=undo D.start z) ha.2
  have hp : CleanWidths g.chart.val g.w (speedAt u) (Hazard.thin u) (undo P.start x) :=
    hb.2.2.2.1
  have hm := Port.walk_across hv
  have hw := Port.front_across K hv he ha.1
  have hr := g.initial hm (D.left.valid hs.1) (Port.rear_across K hs hv hz) hb.2.2.1.1
  have hv' : v = [] := by
    by_contra hn
    obtain ⟨S,hS⟩ := hp.2.2.2
    obtain ⟨z',hz'⟩ := hs.interior_point
    have h₀ : (interior (cone h.chart.val)).Nonempty :=
      ⟨_,undo_inside D.left hs.1 hz'⟩
    have hu' : 0 ≤ speedAt u :=
      mul_nonneg hu.1.le (Real.log_pos ((one_lt_div hu.1).mpr hu.2)).le
    exact (Dusk.separated hm (D.left.valid hs.1) h₀ hw hn (sq_nonneg _) hu' hd hS hr).not_ge
      ((h.segment_le g D P hv).trans ht)
  rw [hv',List.append_nil] at hv
  rw [hv] at hp
  have h₀ : CleanWidths h.chart.val h.w (speedAt u) (Hazard.thin u) (undo D.start x) :=
    ha.2.2.2.1
  have h₁ : h.w = g.w := by
    by_contra hn
    exact (hp.1 _ hn).not_ge (h₀.1 _ (Ne.symm hn)).le
  exact ⟨hv.symm,h.ext g (D.left.unique P.left (congrArg (List.map Arrow.side) hv.symm)).2 h₁⟩

end Site

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
