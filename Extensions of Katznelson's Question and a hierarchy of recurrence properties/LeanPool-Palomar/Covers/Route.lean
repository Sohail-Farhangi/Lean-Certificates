module
public import Covers.Correct

/-! A high step contributes one turn to the opposite answer. The signed low step cancels or completes it. -/
@[expose] public section
noncomputable section
namespace Katznelson.Answer
open Set Topology Filter Function TopologicalSpace Spin Iris Routing Belief Belief.Law
open scoped Quaternion

variable {S : Set Profile} {P : Choice S} {r : Locks} {q : EndLocks}
namespace Path
variable {x y : Path P r q} {a b : Script}

def route (i l : ℕ) (a : Bool) : Script where
  lo t := if t = i then (if a then 1 else -1) else 0
  hi t := if t = l then 1 else 0
  dv t v := if t ≤ l ∧ v.1 = i ∧ v.2 ≠ a then 1 else 0
  root t := if t ≤ i ∧ a then 1 else 0

def Safe (x : Path P r q) (i l : ℕ) (a : Bool) :=
  ∀ t ≥ i, t < l → (P t).val (ask i) ≠ a → (x.cfg t).2.1.tail = 0

theorem Safe.exact {i l : ℕ} {a : Bool} (hl : i < l) (hi : role l = i)
    (hp : (P l).val (ask i) = a) (hs : Safe x i l a) : x.Exact (route i l a) := by
  constructor
  · intro t v
    simp only [route,spark]
    by_cases ht : t = l
    · subst t
      by_cases hv : v.1 = i
      · simp [hi,hv,hp,ne_comm]
      simp [hi,hv,Ne.symm hv]
    have he : t ≤ l ↔ t+1 ≤ l := by omega
    simp [ht,he]
  · intro t v hv
    simp only [route]
    split
    · right
      rename_i hh
      obtain ⟨hl',hi',ha⟩ := hh
      unfold reset
      split
      · rename_i hu
        rw [hi'] at hu
        have hn : (P t).val (ask i) ≠ a := fun h => ha (hu.symm.trans h)
        have ht : t ≠ l := fun he => hn (he.symm ▸ hp)
        rw [hs t (hi' ▸ hv) (hl'.lt_of_ne ht) hn,zero_smul]
      rfl
    exact Or.inl rfl
  · intro t
    by_cases he : t = i
    · cases a <;> simp [route,he,hl.le]
    simp [route,he]
  · intro t
    cases a
    · simp [route]
    by_cases h : t = i
    · simp [route,h,hl.le]
    have he : t ≤ i ↔ t+1 ≤ i := by omega
    simp [route,h,he]
  filter_upwards [eventually_gt_atTop l] with t ht
  simp [route,ht.not_ge,(hl.trans ht).not_ge]

end Path

end Katznelson.Answer
end
