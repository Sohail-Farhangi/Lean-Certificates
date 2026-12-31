module

public import PCoeff.GleamEnds

/-! # Trimmed homogeneous fan visits -/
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


def beam (p : Rows (Fin k)) (i j w : Fin k) (δ u : ℝ) :=
  {y ∈ flash p i j w u |
    0 < ∑ m, y.2 m ∧ collar k * total p y.2 < height p y.2 w ∧ y.1 i ≤ δ * y.1 w}

def lamp (p : Rows (Fin k)) (i j w : Fin k) (δ u : ℝ) :=
  Dock.region p (beam p i j w δ u) (readWidth w)

theorem beam_event (p : Rows (Fin k)) (i j w : Fin k) (δ u : ℝ) :
    Dock.Event (beam p i j w δ u) := by
  constructor
  · have hr : Measurable (fun a : Joint k ↦ row p a.2) :=
      (row p).continuous_of_finiteDimensional.measurable.comp measurable_snd
    have hx (m) : Measurable (fun y : Joint k ↦ y.1 m) :=
      (measurable_pi_apply m).comp measurable_fst
    have hz (m) : Measurable (fun y : Joint k ↦ y.2 m) :=
      (measurable_pi_apply m).comp measurable_snd
    have ht : Measurable (fun y : Joint k ↦ total p y.2) :=
      (total p).continuous_of_finiteDimensional.measurable.comp measurable_snd
    exact (flash_event p i j w u).meas.inter
      ((measurableSet_lt measurable_const (Finset.measurable_fun_sum _ (fun m _ ↦ hz m))).inter
        ((measurableSet_lt (measurable_const.mul ht) ((measurable_pi_apply w).comp hr)).inter
          (measurableSet_le (hx i) (measurable_const.mul (hx w)))))
  intro x z s t hs ht
  simp only [beam,mem_ofPred_eq,(flash_event p i j w u).scale s t hs ht,
    show height p (t • z) = t • height p z from map_smul (row p) _ _,
    map_smul,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,mul_pos_iff_of_pos_left ht,
    mul_left_comm (collar k) t,mul_lt_mul_iff_right₀ ht,mul_left_comm δ s,
    mul_le_mul_iff_right₀ hs]

theorem lamp_le (p : Rows (Fin k)) (i j w : Fin k) (δ u : ℝ) :
    lamp p i j w δ u ⊆ globe p i j w u :=
  fun _ h ↦ ⟨h.1,⟨h.2.1.1.1,h.2.1.2⟩,h.2.2⟩

theorem lamp_meas (p : Rows (Fin k)) (i j w : Fin k) (δ u : ℝ) :
    MeasurableSet (lamp p i j w δ u) :=
  (adm_open p).measurableSet.inter ((event_unit p (beam_event p i j w δ u)).meas.inter
    (measurableSet_Ioc.preimage (read_gauge p w (beam p i j w δ u)).meas))

end Strand

end Hinge

end Prism
end PMix.Fixed
