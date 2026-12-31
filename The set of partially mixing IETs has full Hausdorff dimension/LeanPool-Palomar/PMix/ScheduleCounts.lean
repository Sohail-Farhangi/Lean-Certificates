module

public import PMix.Schedule
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring

/-!
# Counting forced positions in prefixes and moving windows (§6.1)

The proof works for every retained family with the stated pairwise
separation, independently of how that family is selected. Lengths need only
double at each size. The summability assumption is phrased on arbitrary
finite subsets, avoiding a positivity or summability convention for tsums.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace PMix.Schedule

def run (L D : ℕ → ℕ) (p : ℕ × ℕ) : Finset ℕ :=
  Ico (start D p) (start D p + L p.1)

/-- The forced positions in the half-open window [s,s+n). -/
def sites (L D : ℕ → ℕ) (R : Set (ℕ × ℕ)) (s n : ℕ) : Finset ℕ :=
  (Ico s (s+n)).filter (forced L D R)

/-- For n > 0, the selected runs meeting the window; see `mem_hits_iff_inter`. -/
def hits (L D : ℕ → ℕ) (R : Set (ℕ × ℕ)) (s n : ℕ) : Finset (ℕ × ℕ) :=
  ((range (s+n)).product (range (s+n))).filter fun p =>
    p ∈ R ∧ start D p < s+n ∧ s < start D p + L p.1

variable {L D : ℕ → ℕ} {C : ℕ} {R : Set (ℕ × ℕ)} {s n : ℕ}
  {p q : ℕ × ℕ} {δ : ℝ}

private theorem growth_index (hL : ∀ i, 0 < L i)
    (hg : ∀ i j, i < j → 2 * L i ≤ L j) (i : ℕ) : i < L i := by
  induction i with
  | zero => exact hL _
  | succ i ih =>
    have := hg i (i+1) (Nat.lt_succ_self _)
    omega

private theorem period_large (hD : ∀ i, (C+1)*L i ≤ D i / 2) (i : ℕ) :
    L i ≤ D i / 2 := by
  have h := hD i
  rw [Nat.add_mul, one_mul] at h
  omega

private theorem period_pos (hL : ∀ i, 0 < L i)
    (hD : ∀ i, (C+1)*L i ≤ D i / 2) (i : ℕ) : 0 < D i := by
  have := (hL i).trans_le (period_large hD i)
  omega

theorem mem_hits (hL : ∀ i, 0 < L i) (hg : ∀ i j, i < j → 2 * L i ≤ L j)
    (hD : ∀ i, (C+1)*L i ≤ D i / 2) :
    p ∈ hits L D R s n ↔ p ∈ R ∧ start D p < s+n ∧ s < start D p + L p.1 := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  have hi := (growth_index hL hg p.1).trans_le (period_large hD p.1)
  have hj := Nat.le_mul_of_pos_right p.2 (period_pos hL hD p.1)
  have hstart := h.2.1
  unfold start at hstart
  exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩

theorem sites_subset (hL : ∀ i, 0 < L i) (hg : ∀ i j, i < j → 2 * L i ≤ L j)
    (hD : ∀ i, (C+1)*L i ≤ D i / 2) :
    sites L D R s n ⊆ (hits L D R s n).biUnion (run L D) := by
  intro t ht
  obtain ⟨hw, p, hp, hlo, hhi⟩ := mem_filter.mp ht
  have hwin := mem_Ico.mp hw
  exact mem_biUnion.mpr ⟨p, (mem_hits hL hg hD).mpr
    ⟨hp, hlo.trans_lt hwin.2, hwin.1.trans_lt hhi⟩, mem_Ico.mpr ⟨hlo,hhi⟩⟩

private theorem cover_count {F : Finset (ℕ × ℕ)} {W : Finset ℕ}
    (h : W ⊆ F.biUnion (run L D)) : W.card ≤ ∑ p ∈ F, L p.1 := by
  refine (card_le_card h).trans (card_biUnion_le.trans_eq ?_)
  simp [run]

/-- Per-size count: compare occurrence numbers to the first one. -/
private theorem count_size {F : Finset (ℕ × ℕ)} {i : ℕ} {a : ℕ}
    (hi : 0 < D i) (hc : ∀ p ∈ F, p.1 = i)
    (hh : ∀ p ∈ F, start D p < s+n ∧ s < start D p + L p.1)
    (hper : L i ≤ D i) (ha : s = 0 ∨ a = 2) :
    F.card * D i ≤ a * D i + 3*n := by
  rcases F.eq_empty_or_nonempty with he | hne
  · simp [he]
  obtain ⟨q, hq, hmin⟩ := F.exists_min_image Prod.snd hne
  have hq' := (hh q hq).2
  unfold start at hq'
  rw [hc _ hq] at hq'
  have hnum (p) (hp : p ∈ F) : (p.2 - q.2 + 1) * D i ≤ a * D i + 3*n := by
    have hp' := (hh p hp).1
    unfold start at hp'
    rw [hc _ hp] at hp'
    rw [Nat.add_mul, one_mul, Nat.sub_mul]
    rcases ha with h | h
    · omega
    · rw [h]
      omega
  rw [← Nat.le_div_iff_mul_le hi, ← card_range ((a * D i + 3*n) / D i)]
  apply card_le_card_of_injOn (fun p => p.2 - q.2)
  · intro p hp
    exact mem_range.mpr ((Nat.le_div_iff_mul_le hi).mpr (hnum p hp))
  · intro p hp p' hp' he
    have hm := hmin p hp
    have hm' := hmin p' hp'
    exact Prod.ext ((hc _ hp).trans (hc _ hp').symm) (by dsimp at he; omega)

private theorem sum_lengths {F : Finset (ℕ × ℕ)} {a : ℕ}
    (hL : ∀ i, 0 < L i) (hD : ∀ i, (C+1)*L i ≤ D i / 2)
    (hdens : ∀ S : Finset ℕ, (∑ i ∈ S, (L i : ℝ) / D i) ≤ δ / 6)
    (hh : ∀ p ∈ F, start D p < s+n ∧ s < start D p + L p.1)
    (ha : s = 0 ∨ a = 2) :
    ((∑ p ∈ F, L p.1 : ℕ) : ℝ) ≤
      a * ((∑ i ∈ F.image Prod.fst, L i : ℕ) : ℝ) + (δ / 2) * n := by
  let S := F.image Prod.fst
  let J (i : ℕ) := F.filter (fun p => p.1 = i)
  have regroup : (∑ p ∈ F, L p.1) = ∑ i ∈ S, (J i).card * L i := by
    rw [← sum_fiberwise_of_maps_to' (g := Prod.fst) (t := S)
      (fun _ hp => mem_image_of_mem Prod.fst hp) L]
    simp [J]
  have per (i : ℕ) : ((J i).card : ℝ) * L i ≤
      (a : ℝ) * L i + 3 * n * ((L i : ℝ) / D i) := by
    have hi := period_pos hL hD i
    have hcount : (J i).card * D i ≤ a * D i + 3*n :=
      count_size hi (fun _ hp => (mem_filter.mp hp).2)
        (fun p hp => hh p (mem_filter.mp hp).1)
        ((period_large hD i).trans (Nat.div_le_self _ _)) ha
    have hcount' : ((J i).card : ℝ) * D i ≤ (a : ℝ) * D i + 3 * n := by
      exact_mod_cast hcount
    have hpos : (0:ℝ) < D i := by exact_mod_cast hi
    have hc : ((J i).card : ℝ) ≤ (a : ℝ) + 3 * n / D i := by
      rw [add_comm, ← sub_le_iff_le_add, le_div_iff₀ hpos, sub_mul]
      linarith
    refine (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (L i))).trans_eq ?_
    ring
  rw [regroup, Nat.cast_sum, Nat.cast_sum]
  simp only [Nat.cast_mul]
  refine (sum_le_sum (fun i _ => per i)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine add_le_add le_rfl ?_
  have hp : (0 : ℝ) ≤ 3 * n := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_left (hdens S) hp).trans_eq (by ring)

/-- Sum a geometric family by peeling off its maximum, without any assumption
that all the intermediate sizes occur. -/
private theorem geometric_sum (hg : ∀ i j, i < j → 2 * L i ≤ L j)
    (S : Finset ℕ) (h : ∀ i ∈ S, C * L i ≤ n) :
    C * (∑ i ∈ S, L i) ≤ 2*n := by
  induction S using Finset.induction_on_max generalizing n with
  | empty => simp
  | insert i S hlt ih =>
    have hi := h i (mem_insert_self _ _)
    have hr : ∀ j ∈ S, C * L j ≤ C * L i / 2 := by
      intro j hj
      have hm := Nat.mul_le_mul_left C (hg j i (hlt j hj))
      rw [← Nat.mul_assoc, Nat.mul_comm C 2, Nat.mul_assoc] at hm
      omega
    have hrec := ih hr
    rw [sum_insert (fun h' => (hlt i h').false), Nat.mul_add]
    omega

/-- The one-sided prefix estimate does not discard a run. -/
theorem prefix_count (hL : ∀ i, 0 < L i) (hg : ∀ i j, i < j → 2 * L i ≤ L j)
    (hD : ∀ i, (C+1)*L i ≤ D i / 2) (hδ : 0 ≤ δ)
    (hdens : ∀ S : Finset ℕ, (∑ i ∈ S, (L i : ℝ) / D i) ≤ δ / 6)
    (R : Set (ℕ × ℕ)) (n : ℕ) :
    ((sites L D R 0 n).card : ℝ) ≤ δ * n := by
  have hh (p) (hp : p ∈ hits L D R 0 n) := ((mem_hits hL hg hD).mp hp).2
  have hnat := cover_count (sites_subset (R := R) (s := 0) (n := n) hL hg hD)
  refine (Nat.cast_le.mpr hnat).trans ((sum_lengths (a := 0) hL hD hdens hh (.inl rfl)).trans ?_)
  rw [Nat.cast_zero, zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_right (half_le_self hδ) (Nat.cast_nonneg _)

/-- The discarded run is selected by its entire length, not the size of
its intersection with the window. Ties may be broken arbitrarily. -/
theorem window_count (hL : ∀ i, 0 < L i) (hg : ∀ i j, i < j → 2 * L i ≤ L j)
    (hD : ∀ i, (C+1)*L i ≤ D i / 2) (hδ : 0 ≤ δ) (hC : 8 ≤ δ * (C : ℝ))
    (hdens : ∀ S : Finset ℕ, (∑ i ∈ S, (L i : ℝ) / D i) ≤ δ / 6)
    (hsep : R.Pairwise (Separated L D C))
    (hq : q ∈ hits L D R s n) (hmax : ∀ p ∈ hits L D R s n, L p.1 ≤ L q.1) :
    ((sites L D R s n \ run L D q).card : ℝ) ≤ δ * n := by
  let F := (hits L D R s n).erase q
  have hcov : sites L D R s n \ run L D q ⊆ F.biUnion (run L D) := by
    intro t ht
    obtain ⟨ht, hn⟩ := mem_sdiff.mp ht
    obtain ⟨p, hp, hp'⟩ := mem_biUnion.mp (sites_subset hL hg hD ht)
    exact mem_biUnion.mpr ⟨p, mem_erase.mpr
      ⟨fun he => hn (he ▸ hp'), hp⟩, hp'⟩
  have hh (p) (hp : p ∈ F) :=
    ((mem_hits hL hg hD).mp (mem_of_mem_erase hp)).2
  refine (Nat.cast_le.mpr (cover_count hcov)).trans
    ((sum_lengths (a := 2) hL hD hdens hh (.inr rfl)).trans ?_)
  let S := F.image Prod.fst
  have hs (i) (hi : i ∈ S) : C * L i ≤ n := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
    obtain ⟨hn, hp'⟩ := mem_erase.mp hp
    obtain ⟨hpR, hp₁, hp₂⟩ := (mem_hits hL hg hD).mp hp'
    obtain ⟨hqR, hq₁, hq₂⟩ := (mem_hits hL hg hD).mp hq
    have h := hsep hpR hqR hn
    unfold Separated at h
    rw [min_eq_left (hmax p hp')] at h
    omega
  let T := ∑ i ∈ S, L i
  have hgeom : (C : ℝ) * T ≤ 2 * (n : ℝ) := by exact_mod_cast geometric_sum hg S hs
  have hpen : (8 : ℝ) * T ≤ δ * (2 * n) := by
    refine (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hgeom hδ
  rw [Nat.cast_ofNat]
  change 2 * (T : ℝ) + δ / 2 * n ≤ δ * n
  linarith

theorem mem_hits_iff_inter (hL : ∀ i, 0 < L i)
    (hg : ∀ i j, i < j → 2 * L i ≤ L j) (hD : ∀ i, (C+1)*L i ≤ D i / 2)
    (hn : 0 < n) :
    p ∈ hits L D R s n ↔ p ∈ R ∧ (run L D p ∩ Ico s (s+n)).Nonempty := by
  rw [mem_hits hL hg hD]
  constructor
  · rintro ⟨hp, h₁, h₂⟩
    have := hL p.1
    refine ⟨hp, max s (start D p), mem_inter.mpr ⟨?_, ?_⟩⟩ <;>
      apply mem_Ico.mpr <;> omega
  · rintro ⟨hp, t, ht⟩
    obtain ⟨h₁,h₂⟩ := mem_inter.mp ht
    have h₃ := mem_Ico.mp h₁
    have h₄ := mem_Ico.mp h₂
    exact ⟨hp, by omega, by omega⟩

/-- Window form usable without first exhibiting a retained run. -/
theorem window_sparse (hL : ∀ i, 0 < L i) (hg : ∀ i j, i < j → 2 * L i ≤ L j)
    (hD : ∀ i, (C+1)*L i ≤ D i / 2) (hδ : 0 ≤ δ) (hC : 8 ≤ δ * (C : ℝ))
    (hdens : ∀ S : Finset ℕ, (∑ i ∈ S, (L i : ℝ) / D i) ≤ δ / 6)
    (hsep : R.Pairwise (Separated L D C)) (s n : ℕ) :
    sites L D R s n = ∅ ∨ ∃ q ∈ hits L D R s n,
      (∀ p ∈ hits L D R s n, L p.1 ≤ L q.1) ∧
      ((sites L D R s n \ run L D q).card : ℝ) ≤ δ * n := by
  rcases (sites L D R s n).eq_empty_or_nonempty with he | ⟨t,ht⟩
  · exact Or.inl he
  obtain ⟨p,hp,_⟩ := mem_biUnion.mp (sites_subset hL hg hD ht)
  obtain ⟨q,hq,hmax⟩ := (hits L D R s n).exists_max_image (fun p => L p.1) ⟨p,hp⟩
  exact Or.inr ⟨q,hq,hmax,window_count hL hg hD hδ hC hdens hsep hq hmax⟩

def dyadic (i : ℕ) := (2 : ℕ)^i

theorem dyadic_pos (i : ℕ) : 0 < dyadic i := pow_pos (by decide) _

theorem dyadic_growth (i j : ℕ) (h : i < j) : 2 * dyadic i ≤ dyadic j := by
  unfold dyadic
  rw [mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) h

/-- A schedule of sparse, separated, syndetically recurring runs, including
all three quantitative conclusions used in the subsequent window argument. -/
structure Sparse (δ : ℝ) (C : ℕ) (D : ℕ → ℕ) (R : Set (ℕ × ℕ)) : Prop where
  even : ∀ i, Even (D i)
  size : ∀ i, (C+1)*dyadic i ≤ D i / 2
  separated : R.Pairwise (Separated dyadic D C)
  recurrence : ∀ m : ℕ, ∃ B : ℕ, ∀ t : ℕ, ∃ b, t ≤ b ∧ b + m ≤ t + B ∧
    ∀ u, b ≤ u → u < b + m → forced dyadic D R u
  initial : ∀ n : ℕ, ((sites dyadic D R 0 n).card : ℝ) ≤ δ * n
  window : ∀ s n : ℕ, sites dyadic D R s n = ∅ ∨ ∃ q ∈ hits dyadic D R s n,
    (∀ p ∈ hits dyadic D R s n, dyadic p.1 ≤ dyadic q.1) ∧
    ((sites dyadic D R s n \ run dyadic D q).card : ℝ) ≤ δ * n

theorem exists_sparse_schedule (δ : ℝ) (hδ : 0 < δ) :
    ∃ C D R, Sparse δ C D R := by
  obtain ⟨C,D,he,hD,hC,hdens⟩ := exists_periods δ hδ
  obtain ⟨R,hsep,_,hsynd⟩ :=
    exists_schedule dyadic D C dyadic_pos dyadic_growth hD
  refine ⟨C,D,R,he,hD,hsep,?_,prefix_count dyadic_pos dyadic_growth hD hδ.le hdens R,
    window_sparse dyadic_pos dyadic_growth hD hδ.le hC hdens hsep⟩
  intro m
  refine ⟨D m + 2*(C+3)*dyadic m, fun t => ?_⟩
  obtain ⟨b,hb,hend,hfill⟩ := hsynd m t
  have := growth_index dyadic_pos dyadic_growth m
  exact ⟨b,hb,by omega,fun u hu hu' => hfill u hu (by omega)⟩

end PMix.Schedule
