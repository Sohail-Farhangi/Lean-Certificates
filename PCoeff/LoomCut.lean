module

public import PCoeff.LoomOrigin
public import PCoeff.LoomExtra

/-! # Value of a sum with the right endpoint clipped at a cut -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open Prism.Hinge.Strand Matrix
variable {P W : List (Fin k)}

namespace PrismPair
variable {L J : ℝ}

open scoped Classical
variable {P Q : Span} {D E R : Finset Span}

namespace Loom
variable {A B C F G : Finset ℝ} {q q' o o' : ℝ → ℝ} {ξ η : ℝ → List ℝ}
  {X Y Z H : List ℝ}


theorem Record.future (h : Record A B q ξ o) (ha : Disjoint A B) (hc : Closed A B)
    (f : ℝ → ℝ) (t : ℝ) (hf : ∀ a, t ≤ a → f a = 0) :
    partialSum B (f ∘ o) t + value (ξ t) f = ∑ b ∈ B, f (o b) := by
  have hr := h.conserves ha f t
  have hm := h.origins ha hc f
  have he : partialSum A f t = ∑ a ∈ A, f a := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split
    · rfl
    next hn => exact (hf _ (le_of_not_gt hn)).symm
  linarith only [hr,hm,he]

theorem Record.cut_sum (h : Record A B q ξ o) (ha : Disjoint A B) (hc : Closed A B)
    (f : ℝ → ℝ → ℝ) (t : ℝ) (hf : ∀ a, t ≤ a → f a t = 0) :
    (∑ b ∈ B, f (o b) (min t b)) =
      partialSum B (fun b ↦ f (o b) b) t + value (ξ t) (fun a ↦ f a t) := by
  have he := h.future ha hc (fun a ↦ f a t) t hf
  suffices (∑ b ∈ B, f (o b) (min t b)) + partialSum B (fun b ↦ f (o b) t) t =
      partialSum B (fun b ↦ f (o b) b) t + ∑ b ∈ B, f (o b) t by
    rw [← he,← add_assoc] at this
    simp only [Function.comp_def] at this
    linarith only [this]
  rw [partialSum,partialSum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : b < t
  · simp only [hb,ite_true,min_eq_right hb.le]
  simp only [hb,ite_false,min_eq_left (le_of_not_gt hb),add_zero,zero_add]

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
