module

public import PCoeff.GateMany
public import PCoeff.GateEvent
public import PCoeff.DockExpTail

/-! # The logarithmic multiplicity bound controls the visit mass in a block -/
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

namespace Site
variable (h : Site p)

variable {D : Port p E J h.chart.val}



theorem weight (C : Return.Cut p E J) (hs : Standard p)
    (hδ : Real.exp 1 * δ ≤ (Speed.length E)⁻¹)
    (b : Block p E J 1) (W : Finset (Port p E J h.chart.val))
    (hc : ∀ D ∈ W, D.block = b) :
    (∑ D ∈ W, (pairedLaw p E J).real (D.event (h.lower δ Q u))) * 1 ≤
      (roof 1 b + 1) * (pairedLaw p E J).real (Dock.piece p E J Set.univ b) := by
  have := law_one C hs
  let μ := pairedLaw p E J
  let U := W.filter (fun D ↦ h.Paid D 1)
  have hp : ∀ D ∈ W, μ.real (D.event (h.lower δ Q u)) ≠ 0 → h.Paid D 1 := by
    intro D _ hn
    by_contra hD
    apply hn
    suffices hu : μ (D.event (h.lower δ Q u)) = 0 by rw [measureReal_def,hu,ENNReal.toReal_zero]
    suffices hv : ∀ᵐ a ∂μ, a ∉ D.event (h.lower δ Q u) by simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.mp hv
    filter_upwards [law_support C hs] with a ha he
    exact hD (h.paid D C hs hδ ha.2 he)
  rw [← Finset.sum_filter_of_ne hp]
  have hu : ∀ D ∈ U, h.Paid D 1 ∧ D.block = b := fun D hD ↦
    ⟨(Finset.mem_filter.mp hD).2,hc D (Finset.mem_filter.mp hD).1⟩
  have hb : ∑ D ∈ U, μ.real (D.event (h.lower δ Q u)) ≤ ∑ _ ∈ U, μ.real (Dock.piece p E J Set.univ b) := by
    refine Finset.sum_le_sum fun D hD ↦ ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)
    filter_upwards [law_support C hs] with a ha he
    refine ⟨Set.mem_univ _,?_,ha.2⟩
    rw [← (hu D hD).2]
    exact (D.tile_eq ha.1).mp he.1
  rw [Finset.sum_const,nsmul_eq_mul] at hb
  refine (mul_le_mul_of_nonneg_right hb zero_le_one).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (h.many C hs zero_lt_one b U hu) measureReal_nonneg



end Site

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
