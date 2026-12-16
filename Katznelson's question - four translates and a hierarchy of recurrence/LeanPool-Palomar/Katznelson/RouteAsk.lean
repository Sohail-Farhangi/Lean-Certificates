module
public import Katznelson.RouteRuler

/-! Every finite prefix in question order gets a whole batch, with its complete representative profile, not only the individual answers. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

def ask (i : ℕ) := ruler i

theorem ask_le (i : ℕ) : ask i ≤ i := ruler_le i

theorem repeats (k n : ℕ) : ∃ i ≥ n, ask i = k :=
  repeated_question k n

def entry (m : ℕ) (p : Profile) :=
  (Fintype.equivFin (Fin m → Bool) (fun i => p (ask i.val))).val

theorem entry_eq {p p' : Profile} {m : ℕ} (h : entry m p = entry m p') :
    ∀ i < m, p (ask i) = p' (ask i) := by
  have he : (fun i : Fin m => p (ask i.val)) = (fun i => p' (ask i.val)) :=
    (Fintype.equivFin _).injective (Fin.ext h)
  exact fun i hi => congrFun he ⟨i,hi⟩

structure Plan (S : Set Profile) where
  p : ℕ → Profile
  inside : ∀ n, p n ∈ S
  visits : ∀ m, ∀ z ∈ S, ∃ n ≥ m, ∀ i < m, p n (ask i) = z (ask i)

variable {S : Set Profile}

theorem plan (h : S.Nonempty) : Nonempty (Plan S) := by
  classical
  let fits (n : ℕ) (z : Profile) := entry (Nat.unpair n).1 z = (Nat.unpair n).2
  have sel (n : ℕ) : ∃ p ∈ S, ∀ z ∈ S, fits n z → fits n p := by
    by_cases he : ∃ z ∈ S, fits n z
    · obtain ⟨z,hz,hh⟩ := he
      exact ⟨z,hz,fun _ _ _ => hh⟩
    exact ⟨h.choose,h.choose_spec,fun z hz hf => (he ⟨z,hz,hf⟩).elim⟩
  choose f hf hs using sel
  refine ⟨⟨f,hf,fun m z hz => ?_⟩⟩
  let n := Nat.pair m (entry m z)
  refine ⟨n,Nat.left_le_pair m _,entry_eq ?_⟩
  simpa [fits,n] using hs n z hz (by simp [fits,n])

namespace Plan
variable (P : Plan S)

def atRank (t : ℕ) := P.p (batch t)
def answer (t : ℕ) := P.atRank t (ask (role t))

theorem same {n i : ℕ} (hi : i ≤ n) : P.atRank (start n+i) = P.p n := by
  rw [atRank,at_batch hi]

theorem bit {n i : ℕ} (hi : i ≤ n) : P.answer (start n+i) = P.p n (ask i) := by
  rw [answer,P.same hi,at_role hi]

end Plan

end Katznelson.Routing
end
