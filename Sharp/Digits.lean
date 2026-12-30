module

public import Sharp.Trig

/-! # Dissociation and unique bounded digits -/

@[expose] public section

noncomputable section
open Finset

namespace Sharp

def width (L H : ℕ → ℕ) (m : ℕ) := ∑ i ∈ range m, L i * H i

def Separated (L H : ℕ → ℕ) := ∀ m, 3*width L H m < H m

def scales (L : ℕ → ℕ) : ℕ → ℕ := Nat.rec 1 (fun i h => (1 + 3*L i)*h)

def value (H : ℕ → ℕ) (m : ℕ) (e : ℕ → ℤ) : ℤ := ∑ i ∈ range m, e i * H i

def BoundedDigits (L : ℕ → ℕ) (e : ℕ → ℤ) := ∀ i, (e i).natAbs ≤ L i
def Stops (e : ℕ → ℤ) (m : ℕ) := ∀ i, m ≤ i → e i = 0

def Spells (L H : ℕ → ℕ) (r : ℤ) (e : ℕ → ℤ) :=
  BoundedDigits L e ∧ ∃ m, Stops e m ∧ value H m e = r

variable {L H : ℕ → ℕ} {e f : ℕ → ℤ} {m n : ℕ} {r : ℤ}

@[simp] theorem width_succ (L H : ℕ → ℕ) (m : ℕ) :
    width L H (m+1) = width L H m + L m * H m := sum_range_succ _ _

theorem scales_eq (L : ℕ → ℕ) (m : ℕ) : scales L m = 1 + 3*width L (scales L) m := by
  induction m with
  | zero => simp [scales,width]
  | succ m ih =>
    rw [width_succ]
    change (1+3*L m)*scales L m = _
    linear_combination (norm := ring) ih

theorem scales_sep (L : ℕ → ℕ) : Separated L (scales L) :=
  fun m => by have := scales_eq L m; omega

theorem Separated.pos (h : Separated L H) (m : ℕ) : 0 < H m := by
  have := h m
  omega

theorem Separated.large (h : Separated L H) (hp : ∀ i, 0 < L i) (m : ℕ) : m < H m := by
  have he : m ≤ width L H m := by
    calc
      m = ∑ _ ∈ range m, (1:ℕ) := by simp
      _ ≤ _ := sum_le_sum fun i _ => Nat.mul_pos (hp i) (h.pos i)
  have := h m
  omega

@[simp] theorem value_succ (H : ℕ → ℕ) (m : ℕ) (e : ℕ → ℤ) :
    value H (m+1) e = value H m e + e m * H m := sum_range_succ _ _

theorem value_bound (H : ℕ → ℕ) (m : ℕ) (he : BoundedDigits L e) :
    |value H m e| ≤ (width L H m:ℤ) := by
  unfold value width
  push_cast
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ H i), ← Int.natCast_natAbs]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he i) (by positivity)

theorem value_extend (H : ℕ → ℕ) (ha : Stops e m) (hm : m ≤ n) : value H n e = value H m e := by
  induction n, hm using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [value_succ, ha n hn,zero_mul,add_zero,ih]

theorem last_digit (h : Separated L H) (he : BoundedDigits L e) (hf : BoundedDigits L f)
    (heq : value H (m+1) e = value H (m+1) f) : e m = f m := by
  rw [value_succ,value_succ] at heq
  have hs : 3*(width L H m:ℤ) < (H m:ℤ) := by exact_mod_cast h m
  have he' := abs_le.mp (value_bound H m he)
  have hf' := abs_le.mp (value_bound H m hf)
  have hp : (0:ℤ) ≤ H m := by positivity
  rcases lt_trichotomy (e m) (f m) with h'|h'|h'
  · have h'' : e m+1 ≤ f m := by omega
    nlinarith [mul_le_mul_of_nonneg_right h'' hp]
  · exact h'
  · have h'' : f m+1 ≤ e m := by omega
    nlinarith [mul_le_mul_of_nonneg_right h'' hp]


theorem digit_inj (h : Separated L H) (he : BoundedDigits L e) (hf : BoundedDigits L f)
    (heq : value H m e = value H m f) : ∀ i < m, e i = f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hh := last_digit h he hf heq
    rw [value_succ,value_succ,hh] at heq
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|hi
    · exact ih (add_right_cancel heq) i hi
    · exact hi.symm ▸ hh

theorem Separated.unique (h : Separated L H) (he : Spells L H r e) (hf : Spells L H r f) :
    e = f := by
  obtain ⟨he,m,ha,hm⟩ := he
  obtain ⟨hf,n,hb,hn⟩ := hf
  have hx : value H (max m n) e = value H (max m n) f := by
    rw [value_extend H ha (le_max_left _ _),value_extend H hb (le_max_right _ _),hm,hn]
  ext i
  rcases lt_or_ge i (max m n) with hi|hi
  · exact digit_inj h he hf hx i hi
  · rw [ha i (by omega),hb i (by omega)]

theorem digit_update {i : ℕ} (he : BoundedDigits L e) {k : ℤ}
    (hk : k ∈ band (L i)) : BoundedDigits L (Function.update e i k) := by
  intro j
  by_cases h : j = i
  · subst j; rw [Function.update_self]; exact in_band.mp hk
  · rw [Function.update_of_ne h]; exact he j

theorem value_update (H : ℕ → ℕ) (m : ℕ) (e : ℕ → ℤ) (k : ℤ) :
    value H m (Function.update e m k) = value H m e := by
  apply sum_congr rfl
  intro i hi
  rw [Function.update_of_ne (mem_range.mp hi).ne]

theorem finite_spells (he : BoundedDigits L e) (H : ℕ → ℕ) (m : ℕ) :
    ∃ f, Spells L H (value H m e) f := by
  let f := fun i => if i < m then e i else 0
  refine ⟨f, ?_, m, ?_, ?_⟩
  · intro i; unfold f; split
    · exact he i
    · simp
  · intro i hi; simp [f,not_lt.mpr hi]
  · apply sum_congr rfl
    intro i hi; simp [f,mem_range.mp hi]

end Sharp
