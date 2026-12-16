module
public import Katznelson.ListOften

/-! Exchange a fresh independent coordinate and bound the discrepancy of arbitrary bounded observables. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lists
open Finset

variable {X Y : Type} [Fintype X] [Fintype Y] {p : X → Prop} {r : ℝ}

theorem exchange [Nonempty X] [Nonempty Y] (e : X × Y ≃ X × Y)
    (h : ∀ x, Often r (fun y => p (e (x,y)).1)) : Often r p := by
  let f (a : X × Y) := miss (p a.1)
  have he := E_move e f
  rw [E_prod,E_prod f] at he
  have hk : E (fun i => E (fun j => f (i,j))) = E (fun i => miss (p i)) :=
    congr (fun x => E_const (X:=Y) (miss (p x)))
  rw [hk] at he
  rw [Often,← he]
  exact (E_mono (g:=fun _ => r) h).trans_eq (E_const _)

theorem across [Nonempty X] {f g : X → ℝ} {a b : ℝ}
    (h : Often r p) (hf : ∀ x, |f x| ≤ b) (hg : ∀ x, |g x| ≤ b)
    (ha : 0 ≤ a) (k : ∀ x, p x → |f x - g x| ≤ a) :
    |E f - E g| ≤ a + 2*b*r := by
  have hb := (abs_nonneg _).trans (hf (Classical.arbitrary X))
  rw [← E_sub]
  refine (E_abs _).trans ((E_mono (g:=fun i => a + 2*b*miss (p i)) ?_).trans ?_)
  · intro i
    by_cases hi : p i
    · simpa [miss_of hi] using k i hi
    rw [miss_not hi]
    linarith [abs_sub (f i) (g i),hf i,hg i]
  rw [E_add,E_const,E_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity))

end Katznelson.Lists
end
