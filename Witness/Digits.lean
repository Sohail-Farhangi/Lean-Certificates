module
public import Witness.Signs
/-! Natural-number coding of bounded digit strings. -/
@[expose] public section
namespace Witness
open Finset
variable {m B : ℕ}

def pack (B : ℕ) (u : Fin m → ℕ) : ℕ := ∑ i, u i * B^i.val

theorem pack_succ (u : Fin (m+1) → ℕ) :
    pack B u = u 0 + B * pack B (fun i : Fin m => u i.succ) := by
  unfold pack
  rw [Fin.sum_univ_succ,Fin.val_zero,pow_zero,mul_one,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Fin.val_succ,pow_succ]
  ring

theorem pack_bound {u : Fin m → ℕ} (h : ∀ i, u i < B) : pack B u < B^m := by
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    have hx := ih (u := fun i => u i.succ) (fun i => h i.succ)
    rw [pack_succ,pow_succ']
    have hh := Nat.mul_le_mul_left B hx
    rw [Nat.mul_succ] at hh
    have := h 0
    omega

theorem pack_pos {u : Fin m → ℕ} (h : ∀ i, 0 < u i) (hm : 0 < m) (hb : 0 < B) :
    0 < pack B u := by
  let _ : NeZero m := ⟨hm.ne'⟩
  exact sum_pos (fun i _ => Nat.mul_pos (h i) (pow_pos hb _)) univ_nonempty

theorem pack_injective {u v : Fin m → ℕ} (hu : ∀ i, u i < B) (hv : ∀ i, v i < B)
    (e : pack B u = pack B v) : u = v := by
  induction m with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
    rw [pack_succ,pack_succ] at e
    have h₀ : u 0 = v 0 := by
      have hm := congrArg (· % B) e
      simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hu 0),
        Nat.mod_eq_of_lt (hv 0)] using hm
    rw [h₀] at e
    have hB := lt_of_le_of_lt (Nat.zero_le _) (hu 0)
    have tail := ih (fun i => hu i.succ) (fun i => hv i.succ)
      (Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel e))
    funext i
    exact Fin.cases h₀ (fun j => congrFun tail j) i

theorem pack_add (u v : Fin m → ℕ) : pack B (u+v) = pack B u + pack B v := by
  simp only [pack,Pi.add_apply,add_mul,sum_add_distrib]

theorem pack_sum (u : ℕ → Fin m → ℕ) (E : Block) :
    pack B (fun j => ∑ i ∈ E, u i j) = ∑ i ∈ E, pack B (u i) := by
  simp only [pack,sum_mul]
  exact sum_comm

noncomputable def bits (B m : ℕ) (n : ℕ) : Fin m → Bit :=
  if h : 0 < B then
    let _ : Nonempty {u : Fin m → ℕ // ∀ i, u i < B} := ⟨⟨fun _ => 0,fun _ => h⟩⟩
    let z := Function.invFun (fun u : {u : Fin m → ℕ // ∀ i, u i < B} => pack B u.val) n
    fun i => z.val i
  else 0

theorem bits_pack {u : Fin m → ℕ} (hb : 0 < B) (h : ∀ i, u i < B) :
    bits B m (pack B u) = fun i => (u i : Bit) := by
  let X := {v : Fin m → ℕ // ∀ i, v i < B}
  let f : X → ℕ := fun v => pack B v.val
  let _ : Nonempty X := ⟨⟨u,h⟩⟩
  have hi : Function.Injective f :=
    fun v w eq => Subtype.ext (pack_injective v.property w.property eq)
  unfold bits
  rw [dite_eq_left hb]
  change (fun i => ((Function.invFun f (f ⟨u,h⟩)).val i : Bit)) = _
  rw [Function.leftInverse_invFun hi]
end Witness
