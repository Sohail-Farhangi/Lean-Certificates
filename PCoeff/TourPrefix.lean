module

public import PCoeff.TourUniform

/-! # Width separation survives all later return choices -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}

open Matrix Finset
open scoped Matrix
variable {j : Fin k} {v : List (Arrow (Fin k))}

open PMix.Fixed.Suspend
variable {s : Side} {y z : Fin k → ℝ}


open PMix.SectionMap

theorem prefix_distinct [NeZero k] (hl : Walk p l p) (hv : Walk p v p)
    (hp : ∀ i j, 0 < product ℝ v i j)
    (hf : ∀ x : Fin k → ℝ, (∀ i, 0 < x i) → privateWidth p b (product ℝ l *ᵥ x)) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ x ∈ slice (l++v), Distinct p b x d := by
  have h := hl.append hv
  let F := project (product ℝ (l++v))
  have hs : slice (l++v) ⊆ F '' simplex k := by
    have he := h.slice_project (.nil _)
    rw [List.append_nil] at he
    exact he.ge.trans (image_mono inter_subset_right)
  have hc := (simplex_compact k).image_of_continuousOn h.project_cont
  have hn := h.slice_nonempty.mono hs
  have hh : ∀ x ∈ F '' simplex k, (∀ i, 0 < x i) ∧ privateWidth p b x := by
    rintro _ ⟨x,hx,rfl⟩
    have ht := inv_pos.mpr (SectionMap.mass_pos h.positiveColumns.col hx)
    have hu := pos_mul_simplex hp hx
    have he : F x = (mass (product ℝ (l++v)) x)⁻¹ •
        (product ℝ l *ᵥ (product ℝ v *ᵥ x)) := by
      unfold F project
      rw [mulVec_mulVec,product_append]
    rw [he]
    exact ⟨fun i ↦ mul_pos ht (hl.product_pos hu i),(hf _ hu).smul ht⟩
  filter_upwards [distinct_on hc hn hh] with d hd
  exact fun x hx ↦ hd x (hs hx)

end Order

end PMix.Fixed
