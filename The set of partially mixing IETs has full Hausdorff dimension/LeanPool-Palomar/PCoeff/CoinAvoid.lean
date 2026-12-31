module

public import PCoeff.CoinOcc

/-! # A union bound up to the first successful trial -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Coin
open PMix.Fixed.Pressure Real
open scoped Classical
variable {ι : Type*} {n m l r N j d : ℕ} {E F U : Set (List ι)} (G : Gauge ι)

variable (v : List ι)

variable {G} {h H : ℝ} (b : Bulk G h H)
include b


theorem Bulk.dirty (hj : slot v N j ≤ n) :
    stock G n (clean v N j)ᶜ ≤ j * ((G.K*H)^2 * stock G v.length {v}) := by
  induction j with
  | zero => simp [clean,stock,pool,Gauge.mass,Gauge.term]
  | succ i ih =>
    rw [slot_next] at hj
    have he : (clean v N (i+1))ᶜ ⊆ (clean v N i)ᶜ ∪ occurs v (slot v N i) := by
      intro w hw
      by_cases hi : w ∈ clean v N i
      · right
        by_contra hx
        apply hw
        intro s hs
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hs) with ht|rfl
        · exact hi s ht
        exact hx
      exact Or.inl hi
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (incl G he).trans ((cup G _ _ _).trans
      (add_le_add (ih (by omega)) (b.occ v hj)))

theorem Bulk.leftover (hj : slot v N j ≤ n)
    (h₁ : stock G n E ≤ h/4)
    (h₂ : j * ((G.K*H)^2 * stock G v.length {v}) ≤ h/4) :
    h/2 ≤ stock G n (clean v N j ∩ Eᶜ) := by
  have hu : Set.univ ⊆ (clean v N j ∩ Eᶜ) ∪ ((clean v N j)ᶜ ∪ E) := by
    intro w _
    simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff]
    tauto
  have he := (b.low n).trans ((incl G hu).trans ((cup G _ _ _).trans
    (add_le_add le_rfl ((cup G _ _ _).trans (add_le_add
      ((b.dirty v hj).trans h₂) h₁)))))
  linarith only [he]

end Coin

end PMix.Fixed
