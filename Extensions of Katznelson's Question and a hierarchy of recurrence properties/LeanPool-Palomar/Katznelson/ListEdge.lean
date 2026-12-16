module
public import Katznelson.ListInner

/-! An elementary growth bound is enough to discard the ends of each low interval. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists Limit Filter Topology
open scoped Tower.Chain ENNReal

attribute [local instance] streamTop

variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}
namespace Panel
variable (U : Panel A t)

theorem square_le (A : Fleet) (t : ℕ) : (t+1)^2 ≤ (deck A).D A t := by
  induction t with
  | zero => simp [Deck.D]
  | succ t ih =>
    have ha := v_pos t
    have hb := q_pos A t
    have hc := (deck A).long t
    have hf : 4 ≤ V t * (Q A t * (deck A).F t) := by
      exact le_trans (show 4 ≤ (deck A).F t by omega)
        ((Nat.le_mul_of_pos_left _ hb).trans (Nat.le_mul_of_pos_left _ ha))
    rw [Deck.D]
    exact le_trans (by nlinarith [Nat.zero_le t] : (t+1+1)^2 ≤ (t+1)^2 * 4) (Nat.mul_le_mul ih hf)

theorem edge (g : Pos A t → ℕ) (hg : Function.Injective g) :
    Often (rate t) (fun j => t ≤ g j) := by
  apply by_count
  intro S hS
  let k : S → Fin t := fun i => ⟨g i.val,not_le.mp (hS i.val i.property)⟩
  have hin : Function.Injective k := fun u v h => Subtype.ext (hg (congrArg Fin.val h))
  have hs : S.card ≤ t := by simpa using Fintype.card_le_of_injective k hin
  rw [Fintype.card_fin,rate,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  norm_cast
  exact le_trans (show S.card * (t+1) ≤ (t+1)^2 by nlinarith) (square_le A t)

end Panel

end Katznelson.Refresh
end
