module

public import PCoeff.GlowWide
public import PCoeff.GlowEvent

/-! # Almost every sliced profile avoids the excluded charts -/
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


theorem fading_slice (p : Rows (Fin k)) (L : End q P.win B C)
    (ho : (interior (cone q)).Nonempty) (hK : 1 ≤ K) (N₀ : ℕ) :
    Fades (fun u ↦ bad p q P.win C N₀ u ∩ Axis.cap P q K u) := by
  let G := fun u ↦ bad p q P.win C N₀ u ∩ Axis.cap P q K u
  have hm (u) : MeasurableSet (G u) := (region_meas q P.win (shadow_event p L N₀ u)).inter
    ((Axis.cap_tests P P q K).meas (zero_lt_one.trans_le hK) u)
  have hv : P.Envelope q K G := Plan.of_profiles L.valid ho hK hm (fun _ _ _ h ↦ h.2)
  refine fades_empty hv ?_
  intro η hη he
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (wide (ray hK hη he) P p N₀)] with y hy
  filter_upwards [hy] with u hu h
  exact h.1.1.2.1.1.2 (hu h.1.1.1.1)

end Glow
end Gate
end Strand
end Hinge
end Prism
end PMix.Fixed
