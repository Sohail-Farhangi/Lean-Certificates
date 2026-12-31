module

public import PCoeff.MosaicIntegrate

/-! # Conservation on the small pieces for a phase-invariant function -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}

variable {o : Fin k}

variable {u : List (Fin k)} {f g : ℝ → ℝ} {C : ℝ}


theorem splitIntegral (hf : Measurable f) (hb : ∀ t, |f t| ≤ C)
    (ha : a ≤ b) (hc : b ≤ c) :
    ∫ t in Ico a c, f t = (∫ t in Ico a b, f t) + ∫ t in Ico b c, f t := by
  rw [← Ico_union_Ico_eq_Ico ha hc]
  exact setIntegral_union (Set.disjoint_left.mpr (fun _ h₁ h₂ ↦ h₁.2.not_ge h₂.1))
    measurableSet_Ico (integrable hf hb _ _) (integrable hf hb _ _)

theorem small_invariant (h : Rail p w) (hx : ∀ i, 0 < x i)
    (hf : Measurable f) (hb : ∀ t, |f t| ≤ C)
    (he : ∀ t ∈ piece p.top x w, f (p.iet x t) = f t) :
    ∫ t in Ico 0 (period p w x), f (p.iet x t) = ∫ t in Ico 0 (period p w x), f t := by
  have hi := raw_preserves h.ok hx
  have ht := integral_map hi.measurable.aemeasurable
    (hf.aestronglyMeasurable (μ := (volume.restrict (base x)).map (p.iet x)))
  have hu : 0 ≤ period p w x := position_nonneg _ _ hx
  have hv : period p w x ≤ ∑ j, x j := (le_add_of_nonneg_right (hx w).le).trans_eq (h.last_eq x)
  have hs : (∫ t in Ico (period p w x) (∑ j, x j), f (p.iet x t)) =
      ∫ t in Ico (period p w x) (∑ j, x j), f t := by
    apply setIntegral_congr_fun measurableSet_Ico
    intro t hm
    apply he
    rw [piece,h.last_eq]
    exact hm
  rw [hi.map_eq,base,splitIntegral hf hb hu hv,
    splitIntegral (f := fun t ↦ f (p.iet x t)) (hf.comp hi.measurable) (fun _ ↦ hb _) hu hv] at ht
  rw [hs] at ht
  exact add_right_cancel ht.symm

end Mosaic

end PMix.Fixed
