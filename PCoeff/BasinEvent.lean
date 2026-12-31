module

public import PCoeff.PlumeGather
public import PCoeff.FogDew
public import PCoeff.FogDecay
public import PCoeff.CoveTwo
public import PCoeff.GroupingSeparation

/-! # Homogeneous boxes with arbitrary unimodular changes of suspension coordinates -/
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

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}



namespace Basin
open Cavity Plume
variable {D : ProbeSpace k} {P : Module.End ℝ (Space k)} {Q : Space k}


def slab (p : Rows (Fin k)) (w : Fin k) (P : Module.End ℝ (Space k)) (X Y : Space k) :=
  {a : Space k × Space k | ∀ m, |a.1 m| ≤ X m * a.1 w ∧
    |P a.2 m| * a.1 w ≤ Y m * (height p a.2 ⬝ᵥ a.1)}

theorem slab_meas (p : Rows (Fin k)) (w : Fin k) (P : Module.End ℝ (Space k)) (X Y : Space k) :
    MeasurableSet (slab p w P X Y) := by
  have hx (m) : Measurable (fun a : Space k × Space k ↦ a.1 m) :=
    (measurable_pi_apply m).comp measurable_fst
  have hz (m) : Measurable (fun a : Space k × Space k ↦ (P a.2) m) :=
    (measurable_pi_apply m).comp (P.continuous_of_finiteDimensional.measurable.comp measurable_snd)
  simp only [slab,ofPred_and,ofPred_forall]
  exact MeasurableSet.iInter fun m ↦
    (measurableSet_le (continuous_abs.measurable.comp (hx m)) (measurable_const.mul (hx w))).inter
      (measurableSet_le ((continuous_abs.measurable.comp (hz m)).mul (hx w))
        (measurable_const.mul (Sector.pairing_cont (H:=row p)).measurable))

theorem slab_event (p : Rows (Fin k)) (w : Fin k) (P : Module.End ℝ (Space k)) (X Y : Space k) :
    Event (slab p w P X Y) := by
  refine ⟨slab_meas ..,?_⟩
  intro x z s t hs ht
  have h (m) : t * |P z m| * (s * x w) = s*t*(|P z m| * x w) := by ring
  simp only [slab,mem_ofPred_eq,map_smul,Pi.smul_apply,smul_eq_mul,abs_mul,
    abs_of_pos hs,abs_of_pos ht,h,area_scale,mul_left_comm (X _) s,
    mul_left_comm (Y _) (s*t),mul_le_mul_iff_right₀ hs,mul_le_mul_iff_right₀ (mul_pos hs ht)]

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
