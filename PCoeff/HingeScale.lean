module

public import PCoeff.HingePacket

/-! # Independence of the two scale choices in the long-loop event -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Dock
open PMix.Rauzy Return PMix.Marker Suspend Radial Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {A J l v t b : List (Arrow (Fin k))} {x y z : Space k}
  {g : Gaps r A J} {F G : Set (Space k × Space k)}

open Sector
variable {a : Space k × Space k} {P : Space k × Space k → ℝ}

open PMix.Fixed.Clock Traverse.Twins
variable {u d b' : ℝ} {i j o : Fin k}

open Prism.Hinge
variable {w : Fin k} {R δ : ℝ} {D E : Port r A J p}

open Prism
variable {B σ T : ℝ}


theorem packet_event (p : Rows (Fin k)) (i j w : Fin k) (d δ u : ℝ) :
    Event (packet p i j w d δ u) := by
  refine ⟨packet_meas ..,?_⟩
  intro x z s t hs ht
  have h₁ : (∑ m, (t • z) m) = t * ∑ m, z m := by
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  have h₂ : d * total p (t • z) ≤ height p (t • z) w ↔ d * total p z ≤ height p z w := by
    change d * total p _ ≤ row p _ _ ↔ d * total p z ≤ row p _ _
    rw [map_smul,map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm d,
      mul_le_mul_iff_right₀ ht]
  have h₃ : (1-u) * pairing (row p) (s • x) (t • z) =
      s * t * ((1-u)*pairing (row p) x z) := by
    rw [pairing,map_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,pairing]
    ring
  have h₄ : core i w (s • x) (t • z) - |(t • z) j| * (s • x) i =
      s * t * (core i w x z - |z j| * x i) := by
    simp only [core,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos ht]
    ring
  simp only [packet,Set.mem_ofPred_eq,h₁,h₂,h₃,h₄,mul_le_mul_iff_right₀ (mul_pos hs ht),
    mul_pos_iff_of_pos_left ht]
  simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm δ s,mul_le_mul_iff_right₀ hs]

end Dock
end PMix.Fixed
