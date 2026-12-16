module
public import Katznelson.RouteUpper

/-! A mask depends only on higher structural and randomizing digits. The trigger status is determined by the structural digit and that mask. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette
variable {S : Set Profile} (P : Plan S) {A : Fleet}

namespace Layout
variable (F : Layout A) (h : Ready A) (n : ℕ) (z : Digits)

variable {a b : ℤ} {u v : Digits} {i : ℕ}

theorem same_mask (hm : ∀ t, i < t → t < n → u.x t = v.x t ∧ u.d t = v.d t) :
    F.masks h n u i = F.masks h n v i := by
  rw [masks,masks,Finset.sum_apply,Finset.sum_apply]
  apply sum_congr rfl
  intro t ht
  by_cases he : i < t
  · obtain ⟨hx,hd⟩ := hm t he (mem_range.mp ht)
    rw [pour,pour,current,current,hx,hd]
  simp [pour,spill,he]

theorem block_mask (he : a/(F.deck.endAt A i:ℤ) = b/(F.deck.endAt A i:ℤ)) :
    F.masks h n (F.deck.digits A a) i = F.masks h n (F.deck.digits A b) i := by
  apply F.same_mask
  intro t ht _
  exact (F.deck.upper A (Deck.higher (F.deck.divisors A i).2.2 he) ht).2

theorem fixed_high (he : a/(F.deck.D A i:ℤ) = b/(F.deck.D A i:ℤ)) {t : ℕ} (ht : i ≤ t) :
    (F.view P h n (F.deck.digits A a)).bad t = (F.view P h n (F.deck.digits A b)).bad t := by
  have hx := (F.deck.upper A he ht).2.1
  have hy := F.block_mask h n (Deck.higher (((F.deck.divides A ht).trans
    (F.deck.divisors A t).1).trans (F.deck.divisors A t).2.1) he)
  simp only [view,scene,tops,current,hx,hy]

open Filter Limit
theorem constant (i : ℕ) :
    ConstantBlock (display (F.print P h)) (F.deck.D A i) i := by
  filter_upwards with m
  intro x y he
  rw [selected,selected]
  have hh : hits ((F.canvas P h m).cut x) ((F.canvas P h m).view x) i =
      hits ((F.canvas P h m).cut y) ((F.canvas P h m).view y) i := by
    ext t
    rw [in_hits,in_hits]
    change (t < m ∧ i ≤ t ∧ (F.view P h m (F.deck.digits A x)).bad t = true) ↔
        (t < m ∧ i ≤ t ∧ (F.view P h m (F.deck.digits A y)).bad t = true)
    by_cases ht : i ≤ t
    · rw [F.fixed_high P h m he ht]
    simp [ht]
  change choice ((F.canvas P h m).cut x) ((F.canvas P h m).view x) i =
    choice ((F.canvas P h m).cut y) ((F.canvas P h m).view y) i
  unfold choice
  simp only [hh]
  rfl

end Layout

end Katznelson.Routing
end
