module

public import PCoeff.MeshCrystal
public import PCoeff.MeshMeas

/-! # Pointwise stabilization off the two null walls -/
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


def jewel (p : Rows (Fin k)) (i j w : Fin k) :=
  {y : (Fin k → ℝ) × (Fin k → ℝ) |
    flat i j w y.1 ∧ opening p i w y.2 ∧ basisFee i w y.1 y.2 ≤ 1 ∧
      fee p i j w 0 y.1 y.2 ≤ basisFee i w y.1 y.2}

theorem test_le {f g : α → ℝ} (hf : Tendsto f F₀ (𝓝 s)) (hg : Tendsto g F₀ (𝓝 t))
    (hn : s ≠ t) : ∀ᶠ v in F₀, f v ≤ g v ↔ s ≤ t := by
  rcases lt_or_gt_of_ne hn with h|h
  · exact (hf.eventually_lt hg h).mono fun _ hi ↦ iff_of_true hi.le h.le
  exact (hg.eventually_lt hf h).mono fun _ hi ↦ iff_of_false hi.not_ge h.not_ge

def facets (p : Rows (Fin k)) (i j w : Fin k) (a u : ℝ) :=
  inflate i j w a u ⁻¹' crystal p i j w a u

theorem facets_meas (p : Rows (Fin k)) (i j w : Fin k) (a u : ℝ) :
    MeasurableSet (facets p i j w a u) :=
  ((basin_meas p i j w a u).inter (isOpen_interior.measurableSet.preimage measurable_snd)).preimage
    (inflate i j w a u).continuous_of_finiteDimensional.measurable

theorem Corner.settles (h : Corner F₀ b₀ u₀) (L : Fan p i j w) :
    ∀ᵐ y ∂volume, ∀ᶠ t in F₀, y ∈ facets p i j w (b₀ t) (u₀ t) ↔ y ∈ jewel p i j w := by
  filter_upwards [no_ceiling i w,no_wall p i j w] with ⟨x,z⟩ hc hw
  have hl := h.area L x z
  have hs : Tendsto (fun t ↦ u₀ t / b₀ t) F₀ (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.rel,Eventually.of_forall fun t ↦ div_pos (h.small t) (h.pos t)⟩
  filter_upwards [test_le hl tendsto_const_nhds hc,test_le (h.fee p i j w x z) hl hw,
    hs.eventually (steady_agrees p i w z),h.lim.eventually (gt_mem_nhds
      (by norm_num : (0:ℝ) < 1/4))] with t ht hd hz ha
  change (stretch j w (b₀ t) (u₀ t) x,pinch i w (u₀ t / b₀ t) z) ∈
    crystal p i j w (b₀ t) (u₀ t) ↔ _
  rw [crystal_iff L,rim_iff L (h.pos t) ha (h.small t),hz]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr ht
    ((cost_iff L (h.pos t) (h.small t) x z).trans hd)))

end Strand

end Hinge

end Prism
end PMix.Fixed
