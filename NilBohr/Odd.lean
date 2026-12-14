module

public import NilBohr.Piecewise

/-! # The odd-difference construction of Remark 4.6

On the four residue classes modulo four, encode a pair of bits by the
ordered pairs of colors (0,1), (1,2), (0,2), (1,2), respectively. No
color is available on all four residues. Within each parity class a
color determines the original bit, even when the residue changes by two.
-/

@[expose] public section

namespace NilBohr

/-- The complement of the even integers. -/
def offTwo : Set ℕ := {d | d % 2 ≠ 0}

theorem offTwo_syndetic : Syndetic offTwo := by
  refine ⟨1, fun a _ => ?_⟩
  by_cases h : a % 2 = 0
  · exact ⟨1, le_rfl, by change (a + 1) % 2 ≠ 0; omega⟩
  · exact ⟨0, by decide, h⟩

theorem offTwo_not_twoLarge : ¬ TwoLarge offTwo := by
  intro h
  let c : ℕ → Fin 2 := fun n => ⟨n % 2, Nat.mod_lt _ (by decide)⟩
  obtain ⟨a, d, _, _, hd, hmono⟩ := h 2 le_rfl c
  have he := congrArg Fin.val (hmono 1 (by decide))
  change d % 2 ≠ 0 at hd
  simp only [c, one_mul] at he
  omega

namespace OddLift

/-- The allowed colors on a given residue class. -/
def allowed (m : ℕ) (e : Fin 3) : Prop :=
  (m = 0 → e.val ≠ 2) ∧ (m = 2 → e.val ≠ 1) ∧ (m = 1 ∨ m = 3 → e.val ≠ 0)

instance (m : ℕ) (e : Fin 3) : Decidable (allowed m e) := by unfold allowed; infer_instance

def color (χ : ℕ → Fin 2) (n : ℕ) : Fin 3 :=
  if n % 2 = 0 then
    if χ n = 0 then 0 else if n % 4 = 0 then 1 else 2
  else if χ n = 0 then 1 else 2

theorem color_allowed (χ : ℕ → Fin 2) (n : ℕ) : allowed (n % 4) (color χ n) := by
  unfold color
  split_ifs <;> simp only [allowed, Fin.val_zero, Fin.val_one, Fin.val_two] <;> omega

theorem even_step {χ : ℕ → Fin 2} {a d : ℕ}
    (h1 : color χ (a + 1*d) = color χ a)
    (h2 : color χ (a + 2*d) = color χ a)
    (h3 : color χ (a + 3*d) = color χ a) : d % 2 = 0 := by
  have ha := color_allowed χ a
  have h1' := color_allowed χ (a + 1*d)
  have h2' := color_allowed χ (a + 2*d)
  have h3' := color_allowed χ (a + 3*d)
  rw [h1, one_mul, Nat.add_mod a d] at h1'
  rw [h2, Nat.add_mod a (2*d), Nat.mul_mod 2 d] at h2'
  rw [h3, Nat.add_mod a (3*d), Nat.mul_mod 3 d] at h3'
  have aux : ∀ x y : Fin 4, ∀ e : Fin 3,
      allowed x.val e → allowed ((x.val + y.val) % 4) e →
      allowed ((x.val + (2%4*y.val)%4)%4) e →
      allowed ((x.val + (3%4*y.val)%4)%4) e → y.val % 2 = 0 := by decide
  have he := aux ⟨a%4, by omega⟩ ⟨d%4, by omega⟩ (color χ a) ha h1' h2' h3'
  change d % 4 % 2 = 0 at he
  omega

theorem decode {χ : ℕ → Fin 2} {a d j : ℕ}
    (hd : d % 2 = 0) (he : color χ (a + j*d) = color χ a) :
    χ (a + j*d) = χ a := by
  have heven : j*d % 2 = 0 := by rw [Nat.mul_mod, hd, mul_zero]; rfl
  have hp : (a + j*d) % 2 = a % 2 := by omega
  unfold color at he
  rw [hp] at he
  split_ifs at he <;> first | contradiction | omega

end OddLift

/-- Remark 4.6. Adjoining all odd differences to any failure of binary
largeness still leaves a failure of ternary largeness. -/
theorem not_three_large_union_odd {E : Set ℕ} (h : ¬ TwoLarge E) :
    ¬ RLarge (offTwo ∪ E) 3 := by
  intro h3
  apply h
  intro k hk χ
  obtain ⟨a, d, ha, hd, hmem, hm⟩ := h3 (max 4 k) (by omega) (OddLift.color χ)
  have hev := OddLift.even_step (hm 1 (by omega)) (hm 2 (by omega)) (hm 3 (by omega))
  have he : d ∈ E := hmem.resolve_left (fun hn => hn hev)
  exact ⟨a, d, ha, hd, he, fun j hj => OddLift.decode hev (hm j (by omega))⟩

end NilBohr
