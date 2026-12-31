module

public import PCoeff.GateExcluded
public import PCoeff.GatePersist

/-! # Per-profile estimate for the exceptional portion -/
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



theorem fading_slice (p : Rows (Fin k)) (L : End q P.win B C)
    (ho : (interior (cone q)).Nonempty) (hK : 1 ≤ K) (hδ : 0 < δ) (hQ : 0 < Q) :
    Fades (fun u ↦ excluded p q P.win C δ Q u ∩ Axis.cap P q K u) := by
  let G := fun u ↦ excluded p q P.win C δ Q u ∩ Axis.cap P q K u
  let J := fun u ↦ {y : Joint k | Calm p (Hazard.rangeAt Q u) (Hazard.thin u) y.1}
  have hm (u) : MeasurableSet (G u) := (excluded_meas p L δ Q u).inter
    ((Axis.cap_tests P P q K).meas (zero_lt_one.trans_le hK) u)
  have hj (u) : MeasurableSet (J u) :=
    (calm_meas p (Hazard.rangeAt Q u) (Hazard.thin u)).preimage measurable_fst
  have h₁ : P.Envelope q K (fun u ↦ G u ∩ J u) := Plan.of_profiles L.valid ho hK
    (fun u ↦ (hm u).inter (hj u)) (fun _ _ _ h ↦ h.1.2)
  have h₂ : P.Envelope q K (fun u ↦ G u \ J u) := Plan.of_profiles L.valid ho hK
    (fun u ↦ (hm u).diff (hj u)) (fun _ _ _ h ↦ h.1.2)
  refine Fades.cover (fades_empty h₁ ?_) (fades_noisy (p:=p) hK hQ h₂ ?_) ?_
  · intro η hη he
    filter_upwards [(ray hK hη he).signal p L hδ] with y hy
    filter_upwards [hy] with u hu h
    exact forbidden h.1.1.1 h.1.2 (hu h.1.1.1.1)
  · exact fun _ _ _ h ↦ ⟨h.1.1.1.1.1,h.2⟩
  intro u _ y hy
  by_cases hj' : y ∈ J u
  · exact Or.inl ⟨hy,hj'⟩
  exact Or.inr ⟨hy,hj'⟩

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
