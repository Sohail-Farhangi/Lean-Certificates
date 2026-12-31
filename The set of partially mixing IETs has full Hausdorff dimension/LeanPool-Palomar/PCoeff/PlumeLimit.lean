module

public import PCoeff.PlumeSum
public import PCoeff.PlumeBound

/-! # Passing the limit through changing anisotropic profiles -/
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

namespace Plume
open Cavity
variable {D : ProbeSpace k}

variable {f g : Fin k → ℕ} {N₀ : ℕ}

variable {P : Plan k}

def content (W : Set (Joint k)) := ∫ n, areaOf (chunk W n) ∂Measure.count

theorem limit [F₀.IsCountablyGenerated] (P : Plan k) (hp : p.Valid)
    (ho : (interior (cone p)).Nonempty) (Y : α → Set (Joint k)) (W : Set (Joint k))
    (hm : ∀ r, MeasurableSet (Y r))
    (hb : ∀ᶠ r in F₀, ∃ t ∈ Ioc (0:ℝ) 1, Y r ⊆ fitsChart P p t)
    (he : ∀ᵐ y ∂volume, ∀ᶠ r in F₀, y ∈ Y r ↔ y ∈ W) :
    Tendsto (fun r ↦ volume.real (Y r)) F₀ (𝓝 (content W)) := by
  have hl : ∀ᶠ r in F₀, ∀ n, volume (chunk (Y r) n) ≤ ENNReal.ofReal (Cavity.cost k n) := by
    filter_upwards [hb] with r hr
    obtain ⟨t,ht,h⟩ := hr
    intro n
    exact (measure_mono (inter_subset_inter h (disjointed_subset _ n))).trans
      (bins_bound P hp ho ht.1 ht.2 n)
  have hg : ∀ᶠ r in F₀, ∀ n, ‖volume.real (chunk (Y r) n)‖ ≤ Cavity.cost k n :=
    hl.mono fun _ hr n ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hr n)).trans_eq
        (ENNReal.toReal_ofReal (by unfold Cavity.cost; positivity))
  have hs := tendsto_integral_filter_of_dominated_convergence (l:=F₀) (μ:=Measure.count)
    (F:=fun r n ↦ volume.real (chunk (Y r) n)) (f:=fun n ↦ areaOf (chunk W n)) (Cavity.cost k)
    (Eventually.of_forall fun _ ↦ (measurable_of_countable _).aestronglyMeasurable)
    (hg.mono fun _ hr ↦ Eventually.of_forall hr) (integrable_count_iff.mpr (converges k).norm)
    (Eventually.of_forall (chunk_limit Y W hm he))
  refine hs.congr' ((hl.and hg).mono fun r hr ↦ ?_)
  have hi : Integrable (fun n ↦ volume.real (chunk (Y r) n)) Measure.count :=
    integrable_count_iff.mpr (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hr.2 (converges k))
  refine Eq.trans ?_ (split_sum P.win (hm r) hr.1)
  rw [integral_countable hi]
  simp [measureReal_def]

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
