module

public import PCoeff.TwinCount

/-! # Charging a balanced occurrence to its return tile -/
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


def piece (r : Rows (Fin k)) (A J : List (Arrow (Fin k))) (G : Set (Space k × Space k))
    (w : Block r A J 1) := G ∩ (tile w ×ˢ inlet r A)

def Detect (r : Rows (Fin k)) (A J : List (Arrow (Fin k))) (p : Rows (Fin k)) (d : ℝ)
    (F G : Set (Space k × Space k)) :=
  ∀ D : Port r A J p, ∀ a : Space k × Space k, a.1 ∈ slice J → a.2 ∈ inlet r A →
    a ∈ D.event F → D.Active d ∧ a ∈ G

theorem charge_fiber (C : Return.Cut r A J) (hs : Standard r) (hd : 0 < d)
    (H : Detect r A J p d F G) (w : Block r A J 1) (E : Finset (Port r A J p))
    (h : ∀ D ∈ E, D.block = w) :
    (∑ D ∈ E, (pairedLaw r A J).real (D.event F)) * toll A d ≤
      roof 1 w * (pairedLaw r A J).real (piece r A J G w) := by
  have := law_one C hs
  let μ := pairedLaw r A J
  let U := E.filter (fun D ↦ D.Active d)
  have hp : ∀ D ∈ E, μ.real (D.event F) ≠ 0 → D.Active d := by
    intro D _ hn
    by_contra hD
    apply hn
    suffices hu : μ (D.event F) = 0 by rw [measureReal_def,hu,ENNReal.toReal_zero]
    suffices hv : ∀ᵐ a ∂μ, a ∉ D.event F by simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.mp hv
    filter_upwards [law_support C hs] with a ha he
    exact hD (H D a ha.1 ha.2 he).1
  rw [← Finset.sum_filter_of_ne hp]
  have hu : ∀ D ∈ U, D.Active d ∧ D.block = w := fun D hD ↦
    ⟨(Finset.mem_filter.mp hD).2,h D (Finset.mem_filter.mp hD).1⟩
  have hb : ∑ D ∈ U, μ.real (D.event F) ≤ ∑ _ ∈ U, μ.real (piece r A J G w) := by
    refine Finset.sum_le_sum fun D hD ↦ ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)
    filter_upwards [law_support C hs] with a ha he
    refine ⟨(H D a ha.1 ha.2 he).2,?_,ha.2⟩
    rw [← (hu D hD).2]
    exact (D.tile_eq ha.1).mp he.1
  rw [Finset.sum_const,nsmul_eq_mul] at hb
  refine (mul_le_mul_of_nonneg_right hb (toll_pos C hd).le).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (Port.count C hs hd w U hu) measureReal_nonneg

end Dock
end PMix.Fixed
