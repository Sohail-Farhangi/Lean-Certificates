module

public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith

/-! # Separated schedules of arbitrarily long periodic runs (§6.1)

Take periods large enough that `(C+1) * L i ≤ D i / 2`. Along any
conflict from a candidate to a strictly larger candidate, the natural
number `start - (C+1)*length` strictly decreases. Thus the descending
greedy rule is well founded even on the entire infinite candidate set.
-/

@[expose] public section

namespace PMix.Schedule

/-- Start of a candidate of size index `p.1` and occurrence number `p.2`. -/
def start (D : ℕ → ℕ) (p : ℕ × ℕ) : ℕ := D p.1 / 2 + p.2 * D p.1

/-- A selected run forces its half-open interval of symbol positions. -/
def forced (L D : ℕ → ℕ) (R : Set (ℕ × ℕ)) (t : ℕ) : Prop :=
  ∃ p ∈ R, start D p ≤ t ∧ t < start D p + L p.1

/-- The gap is compared with the length of the smaller of the two runs. -/
def Separated (L D : ℕ → ℕ) (C : ℕ) (p q : ℕ × ℕ) : Prop :=
  start D p + L p.1 + C * min (L p.1) (L q.1) ≤ start D q ∨
  start D q + L q.1 + C * min (L p.1) (L q.1) ≤ start D p

variable {L D : ℕ → ℕ} {C : ℕ} {p q : ℕ × ℕ}

theorem Separated.symm (h : Separated L D C p q) : Separated L D C q p := by
  unfold Separated
  rw [min_comm]
  exact Or.symm h

private theorem same_size_aux (hD : ∀ i, (C+1) * L i ≤ D i / 2)
    (hs : p.1 = q.1) (hlt : p.2 < q.2) : Separated L D C p q := by
  have h₁ := Nat.mul_le_mul_right (D q.1) (show p.2 + 1 ≤ q.2 from hlt)
  rw [Nat.succ_mul] at h₁
  have h₂ := hD q.1
  rw [Nat.succ_mul] at h₂
  left
  unfold start
  rw [hs, min_self]
  omega

theorem same_size (hD : ∀ i, (C+1) * L i ≤ D i / 2)
    (hs : p.1 = q.1) (hne : p ≠ q) : Separated L D C p q := by
  rcases lt_or_gt_of_ne (show p.2 ≠ q.2 from fun he => hne (Prod.ext hs he)) with h | h
  · exact same_size_aux hD hs h
  · exact (same_size_aux hD hs.symm h).symm

/-- A strictly decreasing rank for each chain of possible rejections. -/
private def rank (L D : ℕ → ℕ) (C : ℕ) (p : ℕ × ℕ) : ℕ :=
  start D p - (C+1) * L p.1

private theorem rank_lt (hg : ∀ i j, i < j → 2 * L i ≤ L j)
    (hD : ∀ i, (C+1) * L i ≤ D i / 2)
    (hi : p.1 < q.1) (hc : ¬ Separated L D C p q) :
    rank L D C q < rank L D C p := by
  have hL := hg _ _ hi
  have hsize := Nat.mul_le_mul_left (C+1) hL
  rw [two_mul, Nat.mul_add] at hsize
  have hq : (C+1) * L q.1 ≤ start D q := (hD _).trans (Nat.le_add_right _ _)
  have hstart : start D q < start D p + L p.1 + C * min (L p.1) (L q.1) :=
    lt_of_not_ge fun h => hc (.inl h)
  rw [min_eq_left (by omega)] at hstart
  rw [add_assoc, add_comm (L p.1), ← Nat.add_one_mul] at hstart
  unfold rank
  omega

/-- Retain a candidate exactly when no larger conflicting candidate was
retained. The explicit rank guard makes the definition total even on
arbitrary input parameters. -/
private def keep (L D : ℕ → ℕ) (C : ℕ) (p : ℕ × ℕ) : Prop :=
  (measure (rank L D C)).wf.fix (C := fun _ => Prop)
    (fun p f => ∀ q, ∀ h : rank L D C q < rank L D C p,
       p.1 < q.1 → ¬ Separated L D C p q → ¬ f q h) p

private theorem keep_iff (hg : ∀ i j, i < j → 2 * L i ≤ L j)
    (hD : ∀ i, (C+1) * L i ≤ D i / 2) (p : ℕ × ℕ) :
    keep L D C p ↔ ∀ q, p.1 < q.1 → ¬ Separated L D C p q → ¬ keep L D C q := by
  unfold keep
  rw [WellFounded.fix_eq]
  constructor
  · exact fun h q hi hc => h q (rank_lt hg hD hi hc) hi hc
  · exact fun h q _ => h q

theorem exists_separated (hg : ∀ i j, i < j → 2 * L i ≤ L j)
    (hD : ∀ i, (C+1) * L i ≤ D i / 2) :
    ∃ R : Set (ℕ × ℕ), R.Pairwise (Separated L D C) ∧
      ∀ p, p ∉ R → ∃ q ∈ R, p.1 < q.1 ∧ ¬ Separated L D C p q := by
  refine ⟨{p | keep L D C p}, ?_, ?_⟩
  · intro p hp q hq hne
    rcases lt_trichotomy p.1 q.1 with hi | hi | hi
    · by_contra hc
      exact (keep_iff hg hD _).mp hp q hi hc hq
    · exact same_size hD hi hne
    · by_contra hc
      exact (keep_iff hg hD _).mp hq p hi (fun h => hc h.symm) hp
  · intro p hp
    by_contra h
    apply hp
    exact (keep_iff hg hD p).mpr fun q hi hc hq => h ⟨q,hq,hi,hc⟩

/-- Every interval of a full period contains a candidate of the given
size, even near the origin where negative occurrences do not exist. -/
theorem candidate (D : ℕ → ℕ) (i t : ℕ) (hD : 0 < D i) :
    ∃ p : ℕ × ℕ, p.1 = i ∧ t ≤ start D p ∧ start D p ≤ t + D i := by
  by_cases ht : t ≤ D i / 2
  · refine ⟨(i,0),rfl,?_,?_⟩ <;> simp only [start, Nat.zero_mul, Nat.add_zero] <;> omega
  · let u := t - D i / 2
    have h₁ := Nat.div_mul_le_self u (D i)
    have h₂ := Nat.mod_add_div u (D i)
    have h₃ := Nat.mod_lt u hD
    rw [Nat.mul_comm (D i)] at h₂
    have hu : u + D i / 2 = t := Nat.sub_add_cancel (le_of_not_ge ht)
    refine ⟨(i,u / D i + 1),rfl,?_,?_⟩ <;> simp only [start,Nat.succ_mul] <;> omega

/-- A rejected candidate still forces a nearby run of at least the same
length. If the larger run has already begun, start at the window edge. -/
theorem syndetic (hL : ∀ i, 0 < L i) (hg : ∀ i j, i < j → 2 * L i ≤ L j)
    (hD : ∀ i, (C+1) * L i ≤ D i / 2) {R : Set (ℕ × ℕ)}
    (hrej : ∀ p, p ∉ R → ∃ q ∈ R, p.1 < q.1 ∧ ¬ Separated L D C p q)
    (i t : ℕ) : ∃ b, t ≤ b ∧ b + L i ≤ t + D i + 2*(C+3)*L i ∧
      ∀ u, b ≤ u → u < b + L i → forced L D R u := by
  have hpos := hL i
  have hd := hD i
  rw [Nat.succ_mul] at hd
  obtain ⟨p,hp,hlo,hhi⟩ := candidate D i (t + (C+1)*L i) (by omega)
  have hex : ∃ q ∈ R, L i ≤ L q.1 ∧ ¬ Separated L D C p q := by
    by_cases h : p ∈ R
    · refine ⟨p,h,by rw [hp],?_⟩
      unfold Separated
      rw [hp]
      omega
    · obtain ⟨q,hq,hi,hc⟩ := hrej p h
      rw [hp] at hi
      have hl := hg _ _ hi
      exact ⟨q,hq,by omega,hc⟩
  obtain ⟨q,hq,hl,hc⟩ := hex
  unfold Separated at hc
  rw [hp, min_eq_left hl] at hc
  rw [Nat.succ_mul] at hlo hhi
  have hlen : 2*(C+3)*L i = 2*(C*L i) + 6*L i := by
    rw [Nat.mul_assoc, Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc 2 3]
  refine ⟨max t (start D q), le_max_left _ _, ?_, ?_⟩
  · rw [hlen]
    omega
  · intro u hu hu'
    exact ⟨q,hq,by omega,by omega⟩

theorem exists_schedule (L D : ℕ → ℕ) (C : ℕ) (hL : ∀ i, 0 < L i)
    (hg : ∀ i j, i < j → 2 * L i ≤ L j) (hD : ∀ i, (C+1)*L i ≤ D i / 2) :
    ∃ R : Set (ℕ × ℕ), R.Pairwise (Separated L D C) ∧
      (∀ p, p ∉ R → ∃ q ∈ R, p.1 < q.1 ∧ ¬ Separated L D C p q) ∧
      ∀ i t, ∃ b, t ≤ b ∧ b + L i ≤ t + D i + 2*(C+3)*L i ∧
        ∀ u, b ≤ u → u < b + L i → forced L D R u := by
  obtain ⟨R,hsep,hrej⟩ := exists_separated hg hD
  exact ⟨R,hsep,hrej,syndetic hL hg hD hrej⟩

/-- Geometric lengths and sufficiently large even periods meet all the
separation and finite partial-sum bounds needed in the counting argument. -/
theorem exists_periods (δ : ℝ) (hδ : 0 < δ) :
    ∃ (C : ℕ) (D : ℕ → ℕ), (∀ i, Even (D i)) ∧ (∀ i, (C+1)*2^i ≤ D i / 2) ∧
      (8 ≤ δ * (C : ℝ)) ∧
      ∀ S : Finset ℕ, (∑ i ∈ S, ((2^i : ℕ) : ℝ) / (D i : ℝ)) ≤ δ / 6 := by
  obtain ⟨C,hC⟩ := exists_nat_gt (8 / δ)
  have he (i : ℕ) : ∃ p : ℕ, Even p ∧ (C+1)*2^i ≤ p / 2 ∧
      ((2^i : ℕ) : ℝ) / p ≤ (δ / 12) * (1 / (2 : ℝ)) ^ i := by
    let r := (δ / 12) * (1 / (2 : ℝ)) ^ i
    have hr : 0 < r := by unfold r; positivity
    obtain ⟨m,hm⟩ := exists_nat_gt (((2^i : ℕ) : ℝ) / r)
    let b := (C+1)*2^i + m + 1
    refine ⟨b+b, ⟨b,rfl⟩, by unfold b; omega, ?_⟩
    have hp : m < b+b := by unfold b; omega
    have hp₀ : (0 : ℝ) < ↑(b+b) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hp)
    rw [div_le_iff₀ hp₀, mul_comm]
    exact (div_le_iff₀ hr).mp (hm.le.trans (by exact_mod_cast hp.le))
  choose D heven hsize hfrac using he
  refine ⟨C,D,heven,hsize,?_,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hδ).mp hC.le
  · intro S
    refine (Finset.sum_le_sum (s := S) fun i _ => hfrac i).trans ?_
    rw [← Finset.mul_sum]
    have hsum : (∑ i ∈ S, (1/(2 : ℝ))^i) ≤ 2 :=
      (summable_geometric_two.sum_le_tsum S (fun i _ => by positivity)).trans_eq tsum_geometric_two
    exact (mul_le_mul_of_nonneg_left hsum (show 0 ≤ δ / 12 by positivity)).trans_eq (by ring)

end PMix.Schedule
