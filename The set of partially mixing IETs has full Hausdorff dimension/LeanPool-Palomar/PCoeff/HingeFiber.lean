module

public import PCoeff.HingeCount

/-! # Charging a long loop to its detection on a return tile -/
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

def Picks (r : Rows (Fin k)) (A J : List (Arrow (Fin k))) (p : Rows (Fin k)) (i w : Fin k) (R : ℝ)
    (F G : Set (Space k × Space k)) :=
  ∀ D : Port r A J p, ∀ a : Space k × Space k, a.1 ∈ slice J → a.2 ∈ inlet r A →
    a ∈ D.event F → D.Long i w R ∧ a ∈ G

theorem long_fiber (C : Return.Cut r A J) (hs : Standard r) (L : Loop p i w) (hR : 0 < R)
    (H : Picks r A J p i w R F G) (b : Block r A J 1) (E : Finset (Port r A J p))
    (h : ∀ D ∈ E, D.block = b) :
    (∑ D ∈ E, (pairedLaw r A J).real (D.event F)) * R ≤
      (roof 1 b + R) * (pairedLaw r A J).real (piece r A J G b) := by
  have := law_one C hs
  let μ := pairedLaw r A J
  let U := E.filter (fun D ↦ D.Long i w R)
  have hp : ∀ D ∈ E, μ.real (D.event F) ≠ 0 → D.Long i w R := by
    intro D _ hn
    by_contra hD
    apply hn
    suffices hu : μ (D.event F) = 0 by rw [measureReal_def,hu,ENNReal.toReal_zero]
    suffices hv : ∀ᵐ a ∂μ, a ∉ D.event F by simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.mp hv
    filter_upwards [law_support C hs] with a ha he
    exact hD (H D a ha.1 ha.2 he).1
  rw [← Finset.sum_filter_of_ne hp]
  have hu : ∀ D ∈ U, D.Long i w R ∧ D.block = b := fun D hD ↦
    ⟨(Finset.mem_filter.mp hD).2,h D (Finset.mem_filter.mp hD).1⟩
  have hb : ∑ D ∈ U, μ.real (D.event F) ≤ ∑ _ ∈ U, μ.real (piece r A J G b) := by
    refine Finset.sum_le_sum fun D hD ↦ ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)
    filter_upwards [law_support C hs] with a ha he
    refine ⟨(H D a ha.1 ha.2 he).2,?_,ha.2⟩
    rw [← (hu D hD).2]
    exact (D.tile_eq ha.1).mp he.1
  rw [Finset.sum_const,nsmul_eq_mul] at hb
  refine (mul_le_mul_of_nonneg_right hb hR.le).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (Port.long_count C hs L hR b U hu) measureReal_nonneg

end Dock
end PMix.Fixed
