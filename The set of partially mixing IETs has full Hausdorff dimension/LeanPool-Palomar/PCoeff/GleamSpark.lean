module

public import PCoeff.GleamTorch
public import PCoeff.HazardNegligible
public import PCoeff.GleamLow

/-! # An isolated fan indicator without leading-order loss -/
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


variable {Q : ℝ}
def spark (p : Rows (Fin k)) (i j w : Fin k) (δ Q u : ℝ) :=
  {y ∈ beam p i j w δ u | barrier i j w u y.1 ∧ shortScale u*y.1 w < y.1 i ∧
    y.1 ∉ Hazard.alarm p (Hazard.rangeAt Q u) (Hazard.thin u)}

def flare (p : Rows (Fin k)) (i j w : Fin k) (δ Q u : ℝ) :=
  Dock.region p (spark p i j w δ Q u) (readWidth w)

theorem spark_event (p : Rows (Fin k)) (i j w : Fin k) (δ Q u : ℝ) :
    Dock.Event (spark p i j w δ Q u) := by
  constructor
  · have hx (m) : Measurable (fun y : Joint k ↦ y.1 m) :=
      (measurable_pi_apply m).comp measurable_fst
    exact (beam_event p i j w δ u).meas.inter (((barrier_meas i j w u).preimage
      measurable_fst).inter ((measurableSet_lt (measurable_const.mul (hx w)) (hx i)).inter
        (((Hazard.alarm_meas ..).preimage measurable_fst).compl)))
  intro x z s t hs ht
  simp only [spark,mem_ofPred_eq,(beam_event p i j w δ u).scale s t hs ht,
    barrier,fence,Hazard.alarm_iff hs,Pi.smul_apply,smul_eq_mul,mul_left_comm (4*u) s,
    mul_left_comm (shortScale u) s,mul_left_comm (size u) s,mul_le_mul_iff_right₀ hs,mul_lt_mul_iff_right₀ hs]

theorem flare_le (p : Rows (Fin k)) (i j w : Fin k) (δ Q u : ℝ) :
    flare p i j w δ Q u ⊆ torch p i j w δ u :=
  fun _ h ↦ ⟨⟨h.1,⟨h.2.1.1.1,h.2.1.2⟩,h.2.2⟩,h.2.1.1.2.1⟩

theorem torch_le (p : Rows (Fin k)) (i j w : Fin k) (δ Q u : ℝ) :
    torch p i j w δ u ⊆ flare p i j w δ Q u ∪ tiny p i j w u ∪ Hazard.alarmed p i j w Q u := by
  intro y h
  have hg := lamp_le p i j w δ u h.1
  by_cases ha : y.1 ∈ Hazard.alarm p (Hazard.rangeAt Q u) (Hazard.thin u)
  · exact Or.inr ⟨hg,ha⟩
  left
  by_cases ht : y.1 i ≤ shortScale u * y.1 w
  · exact Or.inr ⟨hg,ht⟩
  exact Or.inl ⟨h.1.1,⟨⟨h.1.2.1.1,h.2,not_le.mp ht,ha⟩,h.1.2.1.2⟩,h.1.2.2⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
