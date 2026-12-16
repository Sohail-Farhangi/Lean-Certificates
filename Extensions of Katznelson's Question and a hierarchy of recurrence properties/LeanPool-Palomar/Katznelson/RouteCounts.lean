module
public import Katznelson.RouteFrequency

/-! Uniform digits, summable trigger rarity, profile support, and block constancy for every choice of randomizing lists. Uniqueness will require a specific choice. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette
variable {S : Set Profile} (P : Plan S) {A : Fleet}

namespace Layout
variable (F : Layout A) (h : Ready A) (n : ℕ) (z : Digits)

open Limit Filter

def counts : Counts (F.print P h) S where
  D := F.deck.D A
  large := F.deck.pos A
  rad := v_pos
  growth := F.deck.series A
  low := fun _ => Eventually.of_forall fun _ _ => rfl
  inside := fun _ _ => ⟨P.inside 0,fun _ => P.inside _⟩
  tiles := F.constant P h
  r := testWeight
  finite := by unfold testWeight; rw [ENNReal.tsum_geometric_two]; norm_num
  sparse := by
    intro i
    have hd : 0 < F.deck.endAt A i :=
      Nat.mul_pos (Nat.mul_pos (F.deck.pos A i) (v_pos i)) (q_pos A i)
    refine ⟨_,hd,Eventually.of_forall (fun m a => ?_)⟩
    have hp (t : ℤ) : 0 ≤ alarm P F h m i t := by unfold alarm; split <;> norm_num
    refine (two_tiles hd hp (F.aligned_high P h m i) a).trans ?_
    rw [← add_mul,← two_mul]
    exact mul_le_mul_of_nonneg_right (rate i) (by positivity)

end Layout

end Katznelson.Routing
end
