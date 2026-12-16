module
public import Katznelson.Moves

/-! Reading a walk on rows untouched by resets. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset
variable {n M s N : ℕ} (H : Rows n M s)
    {f : ℕ → H.V} {d : ℕ → ℤ} {j : Fin n} {a : Fin N → H.Letter}

def Follows (j : Fin n) (f : ℕ → H.V) (d : ℕ → ℤ) (a : Fin N → H.Letter) :=
  ∀ t : Fin N, f (t.val+1) = f t + H.motion (a t) ∧ d t = H.change j (a t)

theorem located (h : H.Follows j f d a) (t : ℕ) (ht : t ≤ N) :
    H.location (f 0) a t = f t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [location,dite_eq_left (by omega : t < N),ih (by omega)]
    exact (h ⟨t,by omega⟩).1.symm

theorem reading (h : H.Follows j f d a) {l : Fin M} (hl : l ∈ H.free a)
    (t : ℕ) (ht : t ≤ N) :
    H.addr l j (f t l) = H.addr l j (f 0 l) + (drift d t:ℤ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hu : t < N := ht
    have h₀ : l ∉ H.mark (a ⟨t,hu⟩) :=
      fun he => (mem_sdiff.mp hl).2 (mem_biUnion.mpr ⟨_,mem_univ _,he⟩)
    obtain ⟨hm,hd⟩ := h ⟨t,hu⟩
    change f (t+1) = _ at hm
    change d t = _ at hd
    rw [hm,Pi.add_apply,map_add,ih hu.le,H.motion_addr _ _ _ h₀,
      drift_succ,hd,Int.cast_add,add_assoc]

theorem first_visit {d : ℕ → ℤ} (h : ∀ i < N, |d i| ≤ 1)
    (z : ℤ) (hz : 0 ≤ z) (hgt : z < drift d N) :
    ∃ t : Fin N, drift d t = z := by
  induction N with
  | zero => simp at hgt; omega
  | succ N ih =>
    rw [drift_succ] at hgt
    have hu := (abs_le.mp (h N (by omega))).2
    by_cases he : z < drift d N
    · obtain ⟨t,ht⟩ := ih (fun i hi => h i (by omega)) he
      exact ⟨t.castSucc,ht⟩
    exact ⟨Fin.last _,show drift d N = z by omega⟩

end Katznelson.FiniteRotation.Rows
end
