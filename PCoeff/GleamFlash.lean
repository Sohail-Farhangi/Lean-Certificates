module

public import PCoeff.MeshDiced
public import PCoeff.MeshSecure
public import PCoeff.StrandEvent
public import PCoeff.TwinGauge
public import PCoeff.WardRead

/-! # The homogeneous fan event in the suspension chart -/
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


def flash (p : Rows (Fin k)) (i j w : Fin k) (u : ℝ) :=
  {y : Joint k | Cheap p w y.1 y.2 u ∧
    y.1 j < y.1 i ∧
    u * (height p y.2 ⬝ᵥ y.1) < height p y.2 w * y.1 i ∧
    height p y.2 ⬝ᵥ y.1 < 2 * (height p y.2 w * y.1 w)}

theorem flash_event (p : Rows (Fin k)) (i j w : Fin k) (u : ℝ) :
    Dock.Event (flash p i j w u) := by
  constructor
  · have hr : Measurable (fun a : Joint k ↦ row p a.2) :=
      (row p).continuous_of_finiteDimensional.measurable.comp measurable_snd
    have hx (m) : Measurable (fun y : Joint k ↦ y.1 m) :=
      (measurable_pi_apply m).comp measurable_fst
    have ha := (Sector.pairing_cont (H:=row p)).measurable
    have hz := (measurable_pi_apply w).comp hr
    unfold flash
    simp only [ofPred_and]
    exact (cheap_meas ..).inter ((measurableSet_lt (hx j) (hx i)).inter
        ((measurableSet_lt (measurable_const.mul ha) (hz.mul (hx i))).inter
          (measurableSet_lt ha (measurable_const.mul (hz.mul (hx w))))))
  intro x z s t hs ht
  have hw (m) : height p (t • z) w * (s * x m) = s*t*(height p z w * x m) := by
    rw [show height p (t • z) = t • height p z from map_smul (row p) _ _,
      Pi.smul_apply,smul_eq_mul]
    ring
  simp only [flash,mem_ofPred_eq,cheap_scale hs ht,area_scale,Pi.smul_apply,smul_eq_mul,
    hw,mul_left_comm u (s*t),mul_left_comm (2:ℝ) (s*t),
      mul_lt_mul_iff_right₀ hs,mul_lt_mul_iff_right₀ (mul_pos hs ht)]

end Strand

end Hinge

end Prism
end PMix.Fixed
