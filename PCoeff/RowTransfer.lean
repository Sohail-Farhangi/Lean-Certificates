module

public import PCoeff.RowCount
public import PCoeff.RowStarts

/-! # Domains and images of the padded endpoint sets -/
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

namespace RowArc


theorem Arc.transport (h : Arc T a b L m) (hT : InjOn T (Ico 0 L))
    (ht : t ∈ Ioo 0 L) (ht' : T t ∈ Ioo 0 L) (he : y ∉ Ioo 0 L) (c : ℝ) :
    t ∈ insert a (padded T a m c y) ↔ T t ∈ insert b (padded T a m c y) := by
  have h₁ : t ∈ insert a (padded T a m c y) ↔ t ∈ insert a (pool T a m) := by
    simp only [Finset.mem_insert,mem_padded ht he]
  have h₂ : T t ∈ insert b (padded T a m c y) ↔ T t ∈ insert b (pool T a m) := by
    simp only [Finset.mem_insert,mem_padded ht' he]
  rw [h₁,h₂,starts h.positive,ends_at h.last h.positive]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j,hj,Function.iterate_succ_apply' ..⟩
  rintro ⟨j,hj,hv⟩
  rw [Function.iterate_succ_apply'] at hv
  have hh := h.room j hj.le
  exact ⟨j,hj,hT ⟨hh.1.le,hh.2⟩ ⟨ht.1.le,ht.2⟩ hv⟩

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
