module
public import Katznelson.RouteWash

/-! All digits at and above rank i are constant on each aligned block of length D i. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Limit
variable {S : Set Profile} {P : Plan S} {A : Fleet}
namespace Deck
variable (E : Deck) (A : Fleet)

variable {i t : ℕ} {a b : ℤ}

theorem same {d e v : ℕ} (he : a/(d:ℤ) = b/(d:ℤ)) (hd : d ∣ e) :
    raw e v a = raw e v b := congrArg (fun x : ℤ => x%v) (higher hd he)

theorem upper (he : a/(E.D A i:ℤ) = b/(E.D A i:ℤ)) (ht : i ≤ t) :
    (E.digits A a).w t = (E.digits A b).w t ∧
    (E.digits A a).x t = (E.digits A b).x t ∧
    (E.digits A a).d t = (E.digits A b).d t := by
  obtain ⟨hu,hv,_⟩ := E.divisors A t
  have hd := E.divides A ht
  exact ⟨same he hd,same he (hd.trans hu),same he ((hd.trans hu).trans hv)⟩

end Deck

end Katznelson.Routing
end
