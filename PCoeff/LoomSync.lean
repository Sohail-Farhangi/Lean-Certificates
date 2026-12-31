module

public import PCoeff.LoomCut

/-! # Transport of event data in the open branch -/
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


structure Sync (P : Span) (J : ℝ) (A B F G : Finset ℝ) (q q' : ℝ → ℝ) : Prop where
  size : ∀ t ∈ Ioc P.lo P.hi, load A B t = load F G (t+J)
  first : ∀ t ∈ Ioo P.lo P.hi, t ∈ A ↔ t+J ∈ F
  last : ∀ t ∈ Ioo P.lo P.hi, t ∈ B ↔ t+J ∈ G
  index : ∀ t ∈ Ioo P.lo P.hi, t ∈ A ∪ B → q t = q' (t+J)

theorem Sync.gap (h : Sync P J A B F G q q') (ht : P.lo ≤ t) (hu : u ≤ P.hi)
    (hg : Gap (A ∪ B) t u) : Gap (F ∪ G) (t+J) (u+J) := by
  intro z hz hv
  by_contra! hh
  have hz₁ : t < z-J := by linarith only [hv]
  have hz₂ : z-J < u := by linarith only [hh]
  have hr : z-J ∈ Ioo P.lo P.hi := ⟨ht.trans_lt hz₁,hz₂.trans_le hu⟩
  refine hz₂.not_ge (hg (z-J) ?_ hz₁)
  rw [Finset.mem_union,h.first _ hr,h.last _ hr,sub_add_cancel,← Finset.mem_union]
  exact hz

theorem short_gap (A : Finset ℝ) (P : Span) :
    ∃ r ∈ Ioc P.lo P.hi, Gap A P.lo r := by
  let S := insert P.hi (A.filter (P.lo < ·))
  obtain ⟨r,hr,hm⟩ := S.exists_min_image id (Finset.insert_nonempty _ _)
  refine ⟨r,⟨?_,hm _ (Finset.mem_insert_self ..)⟩,
    fun x hx hl ↦ hm x (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx,hl⟩))⟩
  rcases Finset.mem_insert.mp hr with rfl|hr
  · exact P.lt
  exact (Finset.mem_filter.mp hr).2

end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
