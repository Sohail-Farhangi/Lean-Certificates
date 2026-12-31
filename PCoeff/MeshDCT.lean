module

public import PCoeff.MeshSettle
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # A convergence principle for dominated families of windows -/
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


def areaOf (W : Set ((Fin k → ℝ) × (Fin k → ℝ))) :=
  ∫ y, W.indicator (fun _ ↦ (1:ℝ)) y ∂volume

theorem area_converges [F₀.IsCountablyGenerated]
    (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (Y : α → Set ((Fin k → ℝ) × (Fin k → ℝ))) (W : Set ((Fin k → ℝ) × (Fin k → ℝ)))
    (hm : ∀ t, MeasurableSet (Y t)) (hb : ∀ t, Y t ⊆ bowl p)
    (he : ∀ᵐ y ∂volume, ∀ᶠ t in F₀, y ∈ Y t ↔ y ∈ W) :
    Tendsto (fun t ↦ volume.real (Y t)) F₀ (𝓝 (areaOf W)) := by
  have hh : Integrable ((bowl p).indicator (fun _ ↦ (1:ℝ))) volume :=
    (integrable_indicator_iff (bowl_meas ..)).mpr (integrableOn_const (bowl_finite hp ho).ne)
  have hf := tendsto_integral_filter_of_dominated_convergence
    (l:=F₀) (μ:=volume) (F:=fun t ↦ (Y t).indicator (fun _ ↦ (1:ℝ)))
    (f:=W.indicator (fun _ ↦ (1:ℝ))) _
    (Eventually.of_forall fun t ↦ (measurable_const.indicator (hm t)).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ Eventually.of_forall fun y ↦ by
      by_cases h : y ∈ Y t
      · simp [h,hb t h]
      by_cases g : y ∈ bowl p <;> simp [h,g])
    hh (he.mono fun _ hy ↦ tendsto_const_nhds.congr'
      (hy.mono fun t ht ↦ by simp only [Set.indicator,ht]))
  exact hf.congr fun t ↦ integral_indicator_one (hm t)

theorem facets_bowl (L : Fan p i j w) (ha : 0 < a) (hu : 0 < u) :
    facets p i j w a u ⊆ bowl p :=
  fun _ h ↦ subset_toMeasurable volume _ (mem_iUnion.mpr ⟨i,Cavity.shard_pre L ha hu h.1⟩)

theorem Corner.facet_limit [F₀.IsCountablyGenerated] (h : Corner F₀ b₀ u₀)
    (L : Fan p i j w) (ho : (interior (cone p)).Nonempty) :
    Tendsto (fun t ↦ volume.real (facets p i j w (b₀ t) (u₀ t))) F₀
      (𝓝 (areaOf (jewel p i j w))) :=
  area_converges L.valid ho _ _ (fun _ ↦ facets_meas ..)
    (fun t ↦ facets_bowl L (h.pos t) (h.small t)) (h.settles L)

end Strand

end Hinge

end Prism
end PMix.Fixed
