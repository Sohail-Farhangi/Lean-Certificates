module
public import Covers.Strip

/-! Replace finitely many controls and keep the same entire tail. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stages
open Set Topology Filter Function TopologicalSpace Spin Iris Belief Answer Watch
open scoped Quaternion

variable {S : Set Profile} {P : Choice S} {k : ℕ → Locks}

namespace Strip
variable (x : Strip P k)

theorem replace (c : ℕ → Raw) (hc : c =ᶠ[atTop] x.c) :
    ∃ y, x.Same y ∧ y.c = c := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 hc
  let z : ℕ → ℕ → State S := Nat.rec x.z (fun _ Z t => stage t (P t) (c t,k t) (Z (t+1)))
  let w (t : ℕ) := z (n-t) t
  have hs (t : ℕ) (ht : n ≤ t) : w t = x.z t := by
    unfold w
    rw [Nat.sub_eq_zero_of_le ht]
    rfl

  have hr (t : ℕ) : w t = stage t (P t) (c t,k t) (w (t+1)) := by
    by_cases h : n ≤ t
    · rw [hs _ h,hs _ (by omega),show c t = x.c t from hn t h,x.eqn t]
    unfold w
    rw [show n-t = n-(t+1)+1 by omega]
  exact ⟨⟨c,w,hr⟩,eventually_atTop.2 ⟨n,hs⟩,rfl⟩
end Strip

end Katznelson.Stages
end
