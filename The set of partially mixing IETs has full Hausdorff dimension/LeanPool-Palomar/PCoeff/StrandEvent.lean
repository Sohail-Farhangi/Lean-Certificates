module

public import PCoeff.StrandMeas
public import PCoeff.StrandBalance

/-! # The terminal candidate set is a scale-invariant event -/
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


theorem event (p : Rows (Fin k)) (w : Fin k) (u δ : ℝ) :
    Dock.Event (targets p w u δ) := by
  constructor
  · have H := (cheap_meas p w u).union ((cheap_meas (Shape.turn p) w u).preimage
      (measurable_fst.prodMk measurable_snd.neg))
    have hr : Measurable (fun a : (Fin k → ℝ) × (Fin k → ℝ) ↦ row p a.2) :=
      (row p).continuous_of_finiteDimensional.measurable.comp measurable_snd
    exact H.inter (measurableSet_lt (measurable_const.mul (Sector.pairing_cont (H:=row p)).measurable)
      (((measurable_pi_apply w).comp measurable_fst).mul ((measurable_pi_apply w).comp hr)))
  intro x z s t hs ht
  have hw : (s • x) w * height p (t • z) w = s*t*(x w * height p z w) := by
    rw [show height p (t • z) = t • height p z from map_smul (row p) _ _,
      Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  simp only [targets,Set.mem_ofPred_eq,discount_scale hs ht,area_scale,hw,
    mul_left_comm (1-δ) (s*t),mul_lt_mul_iff_right₀ (mul_pos hs ht)]

end Strand

end Hinge

end Prism
end PMix.Fixed
