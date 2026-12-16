module
public import Katznelson.LocalSpectrum
public import Katznelson.GateScene
public import Katznelson.Force

/-! Reverse each finite batch, but keep the physical order of all batches. This permutation will remove all circular dependencies from the finite choices. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

/-- Batch n occupies positions start n,...,start n+n. -/
def start : ℕ → ℕ
  | 0 => 0
  | n+1 => start n + n + 1

theorem order : StrictMono start := strictMono_nat_of_lt_succ fun n => by
  rw [start]; omega

theorem reach (n : ℕ) : n ≤ start n := order.id_le n

theorem locate (t : ℕ) : ∃ n, start n ≤ t ∧ t ≤ start n+n := by
  induction t with
  | zero => exact ⟨0,by simp [start]⟩
  | succ t ih =>
    obtain ⟨n,hn,ht⟩ := ih
    by_cases h : t = start n+n
    · exact ⟨n+1,by rw [start]; omega,by rw [start]; omega⟩
    exact ⟨n,by omega,by omega⟩

def batch (t : ℕ) := (locate t).choose
def role (t : ℕ) := t - start (batch t)
def rev (t : ℕ) := start (batch t) + (batch t - role t)

theorem position (t : ℕ) :
    start (batch t) ≤ t ∧ t ≤ start (batch t)+batch t := (locate t).choose_spec

theorem at_batch {n i : ℕ} (hi : i ≤ n) : batch (start n+i) = n := by
  obtain ⟨h₁,h₂⟩ := position (start n+i)
  have h₃ := order.lt_iff_lt.mp (show start (batch (start n+i)) < start (n+1) by
    rw [start]; omega)
  have h₄ := order.lt_iff_lt.mp (show start n < start (batch (start n+i)+1) by
    rw [start]; omega)
  omega

theorem at_role {n i : ℕ} (hi : i ≤ n) : role (start n+i) = i := by
  rw [role,at_batch hi,Nat.add_sub_cancel_left]

theorem at_rev {n i : ℕ} (hi : i ≤ n) : rev (start n+i) = start n+(n-i) := by
  rw [rev,at_role hi,at_batch hi]

theorem twice (t : ℕ) : rev (rev t) = t := by
  obtain ⟨h₁,h₂⟩ := position t
  unfold rev
  rw [at_role (Nat.sub_le ..),at_batch (Nat.sub_le ..)]
  unfold role
  omega

theorem prior {t n : ℕ} (ht : t < start n) : rev t < start n := by
  have h := order.lt_iff_lt.mp ((position t).1.trans_lt ht)
  have h' := order.monotone (show batch t+1 ≤ n from h)
  rw [start] at h'
  unfold rev
  omega

theorem earlier {i j n : ℕ} (h : i < j) (hj : j ≤ n) :
    rev (start n+j) < rev (start n+i) := by
  rw [at_rev hj,at_rev (h.le.trans hj)]
  omega

end Katznelson.Routing
end
