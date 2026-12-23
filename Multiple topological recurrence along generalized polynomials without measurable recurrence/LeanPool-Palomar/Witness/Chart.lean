module
public import Witness.Odometer
public import Mathlib.Logic.Equiv.Fintype
/-! Tower rearrangements. At each cut we extend an injection on
the non-reserve levels to an honest permutation of a finite cycle. -/
@[expose] public section
noncomputable section
namespace Witness
namespace Tower
open Filter Finset

structure Chart (q : ℕ) where
  read : ℕ → ℕ
  back : ℕ → ℕ
  lt : ∀ {a}, a < q → read a < q
  back_lt : ∀ {a}, a < q → back a < q
  inv : ∀ {a}, a < q → back (read a) = a
  right : ∀ {a}, a < q → read (back a) = a

namespace Chart
variable {q : ℕ}

def initial (q : ℕ) : Chart q := ⟨id,id,id,id,fun _ => rfl,fun _ => rfl⟩

theorem inj (A : Chart q) {a b} (ha : a < q) (hb : b < q)
    (h : A.read a = A.read b) : a = b := by
  rw [← A.inv ha, ← A.inv hb, h]

def extend (σ : Equiv.Perm (Fin q)) : Chart q where
  read n := if h : n < q then (σ ⟨n,h⟩).val else n
  back n := if h : n < q then (σ.symm ⟨n,h⟩).val else n
  lt := by intro n h; simp [h]
  back_lt := by intro n h; simp [h]
  inv := by intro n h; simp [h]
  right := by intro n h; simp [h]

end Chart

structure Offsets where
  e : ℕ → ℕ
  small : ∀ i, e i ≤ 1
  first : e 0 = 0

namespace Offsets
variable (E : Offsets)
def start (q i : ℕ) := q*i - E.e i

theorem start_eq {q : ℕ} (hp : 0 < q) (i : ℕ) :
    E.start q i + E.e i = q*i := by
  apply Nat.sub_add_cancel
  cases i with
  | zero => simp [E.first]
  | succ i => exact (E.small _).trans (Nat.mul_pos hp (Nat.succ_pos _))

theorem gap {q i j : ℕ} (hp : 0 < q) (h : i < j) :
    E.start q i + (q-1) ≤ E.start q j := by
  have hh := Nat.mul_le_mul_left q (show i+1 ≤ j from h)
  rw [Nat.mul_succ] at hh
  have := E.small j
  have := E.start_eq hp i
  have := E.start_eq hp j
  omega

theorem level_lt {q r i a : ℕ} (hi : i < r) (ha : a+1 < q) :
    E.start q i + a + 1 < q*r := by
  have h := grid_bound hi ha
  unfold start
  omega

theorem same {q i j a b : ℕ} (ha : a+1 < q) (hb : b+1 < q)
    (h : E.start q i + a = E.start q j + b) : i = j ∧ a = b := by
  have hp : 0 < q := by omega
  rcases lt_trichotomy i j with hi|rfl|hi
  · have := E.gap hp hi
    omega
  · exact ⟨rfl,Nat.add_left_cancel h⟩
  · have := E.gap hp hi
    omega

theorem build {q r Q : ℕ} (hp : 0 < q) (he : q*r = Q) (A : Chart q) :
    ∃ B : Chart Q, ∀ m < Q, A.read (m % q) + 1 < q →
      B.read m = E.start q (m/q) + A.read (m % q) := by
  let α := {m : Fin Q // A.read (m.val % q) + 1 < q}
  let f := fun m : α => m.val
  let g : α → Fin Q := fun m =>
    ⟨E.start q (m.val.val / q) + A.read (m.val.val % q),
      (Nat.lt_succ_self _).trans ((E.level_lt (Nat.div_lt_of_lt_mul
        (m.val.isLt.trans_eq he.symm)) m.property).trans_eq he)⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext h
  have hg : Function.Injective g := by
    intro a b h
    obtain ⟨h1,h2⟩ := E.same a.property b.property (congrArg Fin.val h)
    have h3 := A.inj (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) h2
    apply Subtype.ext
    apply Fin.ext
    have := Nat.div_add_mod a.val.val q
    rw [h1,h3,Nat.div_add_mod] at this
    exact this.symm
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  refine ⟨Chart.extend σ,?_⟩
  intro m hm hm'
  change (if h : m < Q then (σ ⟨m,h⟩).val else m) = _
  rw [dite_eq_left hm]
  exact congrArg Fin.val (hσ ⟨⟨m,hm⟩,hm'⟩)
end Offsets

end Tower
end Witness
