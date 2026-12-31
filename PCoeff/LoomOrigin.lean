module

public import PCoeff.LoomConserve

/-! # When the last interval closes every start is used exactly once -/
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


def Closed (A B : Finset ℝ) := ∃ t, (∀ x ∈ A ∪ B, x < t) ∧ load A B t = 0

theorem Record.origins (h : Record A B q ξ o) (ha : Disjoint A B)
    (hc : Closed A B) (f : ℝ → ℝ) : (∑ b ∈ B, f (o b)) = ∑ a ∈ A, f a := by
  obtain ⟨t,ht,he⟩ := hc
  have hv : (ξ t).length = 0 := by exact_mod_cast (h.size t).trans he
  have h₁ : ∀ x ∈ A, x < t := fun x hx ↦ ht x (Finset.mem_union_left _ hx)
  have h₂ : ∀ x ∈ B, x < t := fun x hx ↦ ht x (Finset.mem_union_right _ hx)
  have hh := h.conserves ha f t
  rw [prefix_all h₁,prefix_all h₂,List.length_eq_zero_iff.mp hv] at hh
  simpa [value] using hh

theorem Record.origin_mem (h : Record A B q ξ o) (ha : Disjoint A B)
    (hc : Closed A B) (ht : t ∈ B) : o t ∈ A := by
  by_contra hn
  let f : ℝ → ℝ := fun x ↦ if o t = x then 1 else 0
  have hh := h.origins ha hc f
  have he := Finset.single_le_sum (s:=B) (f:=fun b ↦ f (o b))
    (fun b _ ↦ by unfold f; split <;> norm_num) ht
  rw [hh,Finset.sum_eq_zero (fun a ha ↦ ite_eq_right
    (show o t ≠ a from fun h ↦ hn (h.symm ▸ ha)))] at he
  norm_num [f] at he

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
