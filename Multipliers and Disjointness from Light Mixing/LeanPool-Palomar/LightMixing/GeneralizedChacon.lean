module

public import LightMixing.ProperFactor
public import LightMixing.ThreeIntervals
public import LightMixing.TwoPointExtensions

@[expose] public section

/-! ## LightMixing.RankPlan -/

/-! # A rank-one schedule with bounded internal spacers -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Topology Classical symmDiff

namespace LightMixing.Rank

open ThreeCut

/-- Start of subcolumn k. Only gaps before that subcolumn enter the sum. -/
def offset {d : ℕ} (h : ℕ) (gap : ℕ → Fin (d+1)) (k : ℕ) :=
  ∑ a ∈ Finset.range k, (h + (gap a).val)

structure Plan (d : ℕ) where
  height : ℕ → ℕ
  initial : 0 < height 0
  cuts : ℕ → ℕ
  two : ∀ n, 2 ≤ cuts n
  gap : ℕ → ℕ → Fin (d+1)
  next : ∀ n, height (n+1) =
    offset (height n) (gap n) (cuts n - 1) + height n

namespace Plan

variable {d : ℕ} (P : Plan d)

def start (n k : ℕ) := offset (P.height n) (P.gap n) k

@[simp] theorem start_zero (n) : P.start n 0 = 0 := by simp [start,offset]

theorem start_succ (n k) : P.start n (k+1) = P.start n k + P.height n + (P.gap n k).val := by
  rw [start,start,offset,offset,Finset.sum_range_succ,add_assoc]

theorem start_mono (n) : Monotone (P.start n) :=
  monotone_nat_of_le_succ fun k ↦ by rw [P.start_succ]; omega

theorem next_height (n) :
    P.height (n+1) = P.start n (P.cuts n - 1) + P.height n := P.next n

theorem height_gt (n) : n < P.height n := by
  induction n with
  | zero => exact P.initial
  | succ n ih =>
    have h := P.two n
    have he := P.start_mono n (show 1 ≤ P.cuts n - 1 by omega)
    rw [P.start_succ n 0] at he
    rw [P.next_height]
    omega

theorem height_pos (n) : 0 < P.height n := (Nat.zero_le n).trans_lt (P.height_gt n)

theorem height_mono : StrictMono P.height := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := P.two n
  have he := P.start_mono n (show 1 ≤ P.cuts n - 1 by omega)
  rw [P.start_succ n 0] at he
  rw [P.next_height]
  have := P.height_pos n
  omega

theorem start_strict (n) : StrictMono (P.start n) :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [P.start_succ]; have := P.height_pos n; omega

theorem level_inside {n i k : ℕ} (hi : i < P.height n) (hk : k < P.cuts n) :
    P.start n k + i < P.height (n+1) := by
  rw [P.next_height]
  exact Nat.add_lt_add_of_le_of_lt (P.start_mono _ (by omega)) hi

/-- Number of internal gaps of each length. -/
def count (n : ℕ) (j : Fin (d+1)) :=
  ((Finset.range (P.cuts n - 1)).filter fun k ↦ P.gap n k = j).card

theorem weighted_count (n : ℕ) (b : Fin (d+1) → ℝ) :
    ∑ j, (P.count n j : ℝ) * b j =
      ∑ k ∈ Finset.range (P.cuts n - 1), b (P.gap n k) := by
  have he (j : Fin (d+1)) : (P.count n j : ℝ) * b j =
      ∑ k ∈ Finset.range (P.cuts n - 1), if P.gap n k = j then b j else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    rfl
  simp_rw [he]
  rw [Finset.sum_comm]
  simp

theorem sum_count (n : ℕ) : (∑ j, (P.count n j : ℝ)) = (P.cuts n : ℝ) - 1 := by
  have h := P.two n
  simpa [Nat.cast_sub (show 1 ≤ P.cuts n by omega)] using P.weighted_count n (fun _ ↦ 1)

end Plan

end LightMixing.Rank
end
end

/-! ## LightMixing.RankTower -/

/-! # Measurable rank-one towers for a bounded spacer schedule -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Topology Classical symmDiff

namespace LightMixing.Rank

open ThreeCut

variable {X : Type*} [MeasurableSpace X] {S : Mixing.System Z X} {d : ℕ}

def levels (P : Plan d) (L : ℕ → ℕ → Set X) (n : ℕ) := ⋃ i : Fin (P.height n), L n i

def uniformOn (P : Plan d) (L : ℕ → ℕ → Set X) (n : ℕ) (A : Set X) :=
  ∀ i < P.height n, ∀ x ∈ L n i, ∀ y ∈ L n i, x ∈ A ↔ y ∈ A

/-- Cutting and stacking data. Each old level is partitioned into
the corresponding levels of the new subcolumns. -/
structure Data (S : Mixing.System Z X) (P : Plan d) where
  L : ℕ → ℕ → Set X
  meas : ∀ n i, MeasurableSet (L n i)
  disjoint : ∀ n i j, i < P.height n → j < P.height n → i ≠ j → _root_.Disjoint (L n i) (L n j)
  shift : ∀ n i k, i+k < P.height n → move S k ⁻¹' L n (i+k) = L n i
  cut : ∀ n i, i < P.height n → L n i =
    ⋃ k : Fin (P.cuts n), L (n+1) (P.start n k.val + i)
  exhaust : Tendsto (fun n ↦ S.measure.real (levels P L n)ᶜ) atTop (𝓝 0)
  approximate : ∀ A : Set X, MeasurableSet A → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∃ E : Set X, MeasurableSet E ∧ uniformOn P L n E ∧ S.measure.real (A ∆ E) < ε

namespace Data

variable {P : Plan d} (D : Data S P)

theorem levels_meas (n) : MeasurableSet (levels P D.L n) :=
  MeasurableSet.iUnion fun _ ↦ D.meas _ _

theorem shifted {n i k : ℕ} (hi : i+k < P.height n) {x : X} (hx : x ∈ D.L n i) :
    move S k x ∈ D.L n (i+k) := by
  change x ∈ move S k ⁻¹' _
  rwa [D.shift _ _ _ hi]

theorem measure_level {n i : ℕ} (hi : i < P.height n) :
    S.measure.real (D.L n i) = S.measure.real (D.L n 0) := by
  have hh := D.shift n 0 i (by omega)
  rw [zero_add] at hh
  rw [← hh,(move_preserves S i).measureReal_preimage (D.meas _ _).nullMeasurableSet]

theorem mass (n : ℕ) :
    S.measure.real (levels P D.L n) = (P.height n : ℝ) * S.measure.real (D.L n 0) := by
  rw [levels,measureReal_iUnion_fintype]
  · simp_rw [fun i : Fin (P.height n) ↦ D.measure_level i.isLt]
    simp
  · exact fun i j h ↦ D.disjoint n _ _ i.isLt j.isLt (mt Fin.ext h)
  · exact fun _ ↦ D.meas _ _

theorem mass_le (n : ℕ) : (P.height n : ℝ) * S.measure.real (D.L n 0) ≤ 1 := by
  rw [← D.mass]
  simp

theorem base_vanish : Tendsto (fun n ↦ S.measure.real (D.L n 0)) atTop (𝓝 0) := by
  apply squeeze_zero (fun n ↦ measureReal_nonneg) _ tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ) + 1),mul_comm]
  have hn : (n:ℝ)+1 ≤ P.height n := by exact_mod_cast P.height_gt n
  exact (mul_le_mul_of_nonneg_right hn measureReal_nonneg).trans (D.mass_le n)

theorem column_in {n i k} (hi : i < P.height n) (hk : k < P.cuts n) :
    D.L (n+1) (P.start n k + i) ⊆ D.L n i := by
  rw [D.cut n i hi]
  exact fun _ hx ↦ mem_iUnion.mpr ⟨⟨k,hk⟩,hx⟩

theorem first_in {n i} (hi : i < P.height n) : D.L (n+1) i ⊆ D.L n i := by
  have h := P.two n
  simpa using D.column_in hi (show 0 < P.cuts n by omega)

theorem nested {n m i} (hi : i < P.height n) (hle : n ≤ m) : D.L m i ⊆ D.L n i := by
  induction m,hle using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k hk ih => exact (D.first_in (hi.trans_le (P.height_mono.monotone hk))).trans ih

theorem cut_disjoint {n i} (hi : i < P.height n) :
    Pairwise (fun k l : Fin (P.cuts n) ↦
      _root_.Disjoint (D.L (n+1) (P.start n k.val + i)) (D.L (n+1) (P.start n l.val + i))) :=
  fun k l h ↦ D.disjoint _ _ _ (P.level_inside hi k.isLt) (P.level_inside hi l.isLt)
    (fun he ↦ h (Fin.ext ((P.start_strict n).injective (Nat.add_right_cancel he))))

theorem cut_mass (n : ℕ) :
    S.measure.real (D.L n 0) = (P.cuts n : ℝ) * S.measure.real (D.L (n+1) 0) := by
  have h := P.height_pos n
  rw [D.cut n 0 h,measureReal_iUnion_fintype (D.cut_disjoint h) (fun _ ↦ D.meas _ _)
    (fun _ ↦ measure_ne_top _ _)]
  simp_rw [fun k : Fin (P.cuts n) ↦ D.measure_level (P.level_inside h k.isLt)]
  simp

end Data
end LightMixing.Rank
end
end

/-! ## LightMixing.RankMove -/

/-! # Backward shifts and uniform level tests -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Topology Classical symmDiff

namespace LightMixing.Rank

open ThreeCut

variable {X : Type*} [MeasurableSpace X] {d : ℕ}

def back (j : Fin (d+1)) : Z := Multiplicative.ofAdd (-(j.val : ℤ))

theorem moved_back (S : Mixing.System Z X) (j : Fin (d+1)) (x : X) :
    move S j.val (S.act (back j) x) = x := by
  change (S.act (Multiplicative.ofAdd (j.val : ℤ)) ∘
    S.act (Multiplicative.ofAdd (j.val : ℤ))⁻¹) x = _
  rw [← S.act_mul,mul_inv_cancel,S.act_one]
  rfl

namespace Data

variable {S : Mixing.System Z X} {P : Plan d} (D : Data S P)
    {n m i k : ℕ} {A B : Set X}

theorem backward_level (hi : i < P.height m) (hd : d ≤ i)
    (j : Fin (d+1)) {x : X} (hx : x ∈ D.L m i) :
    S.act (back j) x ∈ D.L m (i-j.val) := by
  have hh := j.isLt
  rw [← D.shift m (i-j.val) j.val (by omega),mem_preimage,
    moved_back,Nat.sub_add_cancel (by omega : j.val ≤ i)]
  exact hx

def label (n i : ℕ) (B : Set X) (j : Fin (d+1)) : ℝ :=
  if D.L n (i-j.val) ⊆ B then 1 else 0

theorem label_nonneg (n i B j) : 0 ≤ D.label n i B j := by unfold label; split <;> norm_num

theorem label_upper (n i B j) : D.label n i B j ≤ 1 := by unfold label; split <;> norm_num

theorem uniform_test {V : Set X} (hi : i < P.height n) (ub : uniformOn P D.L n B)
    {f : X → X} (j : Fin (d+1)) (hf : MapsTo f V (D.L n (i-j.val))) :
    S.measure.real (V ∩ f ⁻¹' B) = S.measure.real V * D.label n i B j := by
  unfold label
  split_ifs with h
  · rw [inter_eq_self_of_subset_left (show V ⊆ f ⁻¹' B from fun _ hx ↦ h (hf hx)),mul_one]
  rw [show V ∩ f ⁻¹' B = ∅ from eq_empty_of_forall_notMem ?_,measureReal_empty,mul_zero]
  rintro x ⟨hx,hx'⟩
  exact h (fun y hy ↦ (ub _ (by omega) _ (hf hx) y hy).mp hx')

theorem backward_test (hi : i < P.height n) (hd : d ≤ i) (ub : uniformOn P D.L n B)
    (j : Fin (d+1)) :
    S.measure.real (D.L n i ∩ S.act (back j) ⁻¹' B) =
      S.measure.real (D.L n 0) * D.label n i B j := by
  rw [D.uniform_test hi ub j (fun _ hx ↦ D.backward_level hi hd j hx),D.measure_level hi]

theorem internal_move (hi : i < P.height m) (hd : d ≤ i) (hk : k < P.cuts m - 1) :
    MapsTo (move S (P.height m)) (D.L (m+1) (P.start m k + i))
      (D.L m (i - (P.gap m k).val)) := by
  have hj := (P.gap m k).isLt
  have hs : P.start m k + i + P.height m =
      P.start m (k+1) + (i - (P.gap m k).val) := by
    rw [P.start_succ]
    omega
  have he : i - (P.gap m k).val < P.height m := by omega
  intro x hx
  apply D.column_in he (show k+1 < P.cuts m by omega)
  rw [← hs]
  exact D.shifted (by rw [hs]; exact P.level_inside he (show k+1 < P.cuts m by omega)) hx

end Data
end LightMixing.Rank
end
end

/-! ## LightMixing.RankInterior -/

/-! # Discarding the bottom levels and proving freeness -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Topology Classical symmDiff

namespace LightMixing.Rank.Data

open ThreeCut

variable {X : Type*} [MeasurableSpace X] {S : Mixing.System Z X}
    {d : ℕ} {P : Plan d} (D : Data S P) {n i k : ℕ} {A B : Set X}


def interior (n k : ℕ) : Set X := ⋃ i : Fin (P.height n - k), D.L n (i.val+k)

theorem interior_meas (n k) : MeasurableSet (D.interior n k) :=
  MeasurableSet.iUnion fun _ ↦ D.meas n _

theorem interior_bound {n k : ℕ} (i : Fin (P.height n - k)) :
    i.val + k < P.height n := by omega

theorem interior_disjoint (n k) :
    Pairwise (fun i l : Fin (P.height n - k) ↦
      _root_.Disjoint (D.L n (i.val+k)) (D.L n (l.val+k))) :=
  fun i l h ↦ D.disjoint n _ _ (interior_bound i) (interior_bound l)
    (fun he ↦ h (Fin.ext (Nat.add_right_cancel he)))

theorem interior_mass (n k) :
    S.measure.real (D.interior n k) = (↑(P.height n - k) : ℝ) * S.measure.real (D.L n 0) := by
  rw [interior,measureReal_iUnion_fintype (D.interior_disjoint n k) (fun _ ↦ D.meas _ _)
    (fun _ ↦ measure_ne_top _ _)]
  simp_rw [fun i : Fin (P.height n - k) ↦ D.measure_level (interior_bound i)]
  simp

theorem interior_vanish (k) :
    Tendsto (fun n ↦ S.measure.real (D.interior n k)ᶜ) atTop (𝓝 0) := by
  have h := D.exhaust.add (D.base_vanish.const_mul (k : ℝ))
  rw [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [measureReal_compl (D.levels_meas n),measureReal_compl (D.interior_meas n k),
    D.mass,D.interior_mass,Nat.cast_sub (hn.trans (P.height_gt n).le)]
  ring

include D

theorem free_nat (hk : 0 < k) : ∀ᵐ x ∂S.measure, move S k x ≠ x := by
  apply ae_iff.mpr
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  apply le_antisymm _ measureReal_nonneg
  apply ge_of_tendsto (D.interior_vanish k)
  refine Eventually.of_forall fun n ↦ measureReal_mono ?_
  intro x hx hx'
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
  have he : move S k x = x := not_not.mp hx
  have h := interior_bound i
  have hi₀ : x ∈ D.L n i.val := by
    rwa [← D.shift n i.val k h,mem_preimage,he]
  exact Set.disjoint_left.mp (D.disjoint n _ _ (by omega : i.val < P.height n) h
    (by omega)) hi₀ hi

theorem free : ∀ᵐ x ∂S.measure, ∀ n : ℤ, n ≠ 0 → S.act (Multiplicative.ofAdd n) x ≠ x := by
  apply ae_all_iff.mpr
  intro n
  by_cases hn : n = 0
  · simp [hn]
  filter_upwards [D.free_nat (Int.natAbs_pos.mpr hn)] with x hx
  intro _ he
  apply hx
  unfold move
  rcases abs_case (Multiplicative.ofAdd n) with h|h
  · exact (congrArg (fun g ↦ S.act g x) h).trans he
  · refine (congrArg (fun g ↦ S.act g x) h).trans ?_
    exact (congrArg (S.act (Multiplicative.ofAdd n)⁻¹) he.symm).trans (inverse_left S _ _)

end LightMixing.Rank.Data
end
end

/-! ## LightMixing.RankFrequencies -/

/-! # Counting gaps in every enclosing tower -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Topology Classical symmDiff

namespace LightMixing.Rank.Plan

open ThreeCut

variable {d : ℕ} (P : Plan d)

def copies (n k : ℕ) := ∏ i ∈ Finset.range k, P.cuts (n+i)

@[simp] theorem copies_zero (n) : P.copies n 0 = 1 := by simp [copies]

theorem copies_succ (n k) : P.copies n (k+1) = P.copies n k * P.cuts (n+k) := by
  simp [copies,Finset.prod_range_succ]

theorem copies_tail (n k) : P.copies n (k+1) = P.copies (n+1) k * P.cuts n := by
  rw [copies,Finset.prod_range_succ',copies]
  simp [add_comm,add_left_comm]

theorem copies_gt (n k) : k < P.copies n k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [P.copies_succ]
    have h := Nat.mul_le_mul_left (P.copies n k) (P.two (n+k))
    omega

theorem copies_pos (n k) : 0 < P.copies n k := (Nat.zero_le k).trans_lt (P.copies_gt n k)

theorem cuts_pos (n) : 0 < (P.cuts n : ℝ) :=
  Nat.cast_pos.mpr (by have := P.two n; omega)

theorem inverse_copies (n) : Tendsto (fun k ↦ 1 / (P.copies n k : ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero (fun k ↦ by positivity) _ tendsto_one_div_add_atTop_nhds_zero_nat
  intro k
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast P.copies_gt n k)

/-- The proportion contributed by the new gaps at the k-th stage
after tower n, dividing by all copies including the last one. -/
def term (n k : ℕ) (j : Fin (d+1)) : ℝ :=
  (P.count (n+k) j : ℝ) / P.copies n (k+1)

def freq (n k : ℕ) (j : Fin (d+1)) : ℝ :=
  ∑ m ∈ Finset.range k, P.term n m j

theorem term_nonneg (n k j) : 0 ≤ P.term n k j := by unfold term; positivity

theorem freq_nonneg (n k j) : 0 ≤ P.freq n k j :=
  Finset.sum_nonneg fun _ _ ↦ P.term_nonneg _ _ _

theorem term_sum (n k) : ∑ j, P.term n k j =
    1 / (P.copies n k : ℝ) - 1 / (P.copies n (k+1) : ℝ) := by
  unfold term
  rw [← Finset.sum_div,P.sum_count,P.copies_succ,Nat.cast_mul]
  have h₁ : 0 < (P.copies n k : ℝ) := Nat.cast_pos.mpr (P.copies_pos n k)
  have h₂ := P.cuts_pos (n+k)
  field_simp

theorem freq_sum (n k) : ∑ j, P.freq n k j = 1 - 1 / (P.copies n k : ℝ) := by
  unfold freq
  rw [Finset.sum_comm]
  simp_rw [P.term_sum]
  rw [Finset.sum_range_sub' (fun m ↦ 1 / (P.copies n m : ℝ))]
  simp

def weight (n : ℕ) (j : Fin (d+1)) := ⨆ k, P.freq n k j

theorem freq_limit (n j) : Tendsto (fun k ↦ P.freq n k j) atTop (𝓝 (P.weight n j)) := by
  apply tendsto_atTop_ciSup
  · apply monotone_nat_of_le_succ
    intro k
    rw [freq,freq,Finset.sum_range_succ]
    exact le_add_of_nonneg_right (P.term_nonneg _ _ _)
  refine ⟨1,?_⟩
  rintro _ ⟨k,rfl⟩
  apply (Finset.single_le_sum (fun i _ ↦ P.freq_nonneg n k i) (Finset.mem_univ j)).trans
  rw [P.freq_sum]
  exact sub_le_self _ (by positivity)

theorem weight_nonneg (n j) : 0 ≤ P.weight n j :=
  ge_of_tendsto (P.freq_limit n j) (Eventually.of_forall fun _ ↦ P.freq_nonneg _ _ _)

theorem weight_sum (n) : ∑ j, P.weight n j = 1 := by
  have ht := tendsto_finsetSum Finset.univ (fun j _ ↦ P.freq_limit n j)
  simp_rw [P.freq_sum] at ht
  exact tendsto_nhds_unique ht (by simpa using (P.inverse_copies n).const_sub 1)

end LightMixing.Rank.Plan
end
end

/-! ## LightMixing.RankCounts -/

/-! # Finite gap counts and the first-stage recursion -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Topology Classical symmDiff

namespace LightMixing.Rank.Plan

open ThreeCut

variable {d : ℕ} (P : Plan d)

/-- Every new stack repeats the old gaps once per cut and adds
precisely its internal gaps between these blocks. -/
def gapCount (n : ℕ) (j : Fin (d+1)) : ℕ → ℕ
  | 0 => 0
  | k+1 => gapCount n j k * P.cuts (n+k) + P.count (n+k) j

theorem freq_count (n k j) :
    P.freq n k j = (P.gapCount n j k : ℝ) / P.copies n k := by
  induction k with
  | zero => simp [freq,gapCount]
  | succ k ih =>
    rw [freq,Finset.sum_range_succ,← freq,ih,term,gapCount,P.copies_succ]
    push_cast
    have h₁ : 0 < (P.copies n k : ℝ) := Nat.cast_pos.mpr (P.copies_pos n k)
    have h₂ := P.cuts_pos (n+k)
    field_simp

theorem term_tail (n k j) :
    (P.cuts n : ℝ) * P.term n (k+1) j = P.term (n+1) k j := by
  rw [term,term,P.copies_tail n (k+1),Nat.cast_mul,
    show n + (k+1) = n+1+k by omega]
  have hc := P.cuts_pos n
  have hp : 0 < (P.copies (n+1) (k+1) : ℝ) := Nat.cast_pos.mpr (P.copies_pos _ _)
  field_simp

theorem weight_rec (n j) :
    (P.cuts n : ℝ) * P.weight n j = P.count n j + P.weight (n+1) j := by
  have ht := ((P.freq_limit n j).comp (tendsto_add_atTop_nat 1)).const_mul (P.cuts n : ℝ)
  refine tendsto_nhds_unique ht ?_
  apply ((P.freq_limit (n+1) j).const_add (P.count n j : ℝ)).congr'
  filter_upwards with k
  simp only [Function.comp_apply,freq,Finset.sum_range_succ']
  rw [mul_add,Finset.mul_sum]
  simp_rw [P.term_tail]
  have h : (P.cuts n : ℝ) * P.term n 0 j = P.count n j := by
    rw [term,P.copies_succ,P.copies_zero,Nat.one_mul,Nat.add_zero]
    have := P.cuts_pos n
    field_simp
  rw [h,add_comm]

theorem average_rec (n) (b : Fin (d+1) → ℝ) :
    (P.cuts n : ℝ) * (∑ j, P.weight n j * b j) =
    (∑ k ∈ Finset.range (P.cuts n - 1), b (P.gap n k)) +
      ∑ j, P.weight (n+1) j * b j := by
  rw [← P.weighted_count,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc,P.weight_rec,add_mul]

end LightMixing.Rank.Plan
end
end

/-! ## LightMixing.RankSlices -/

/-! # The final subcolumn and recursion through an arbitrary number of enclosing towers -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Topology Classical symmDiff

namespace LightMixing.Rank.Data

open ThreeCut

variable {X : Type*} [MeasurableSpace X] {S : Mixing.System Z X}
    {d : ℕ} {P : Plan d} (D : Data S P) {n i k : ℕ} {A B : Set X}

def test (m i : ℕ) (B : Set X) : ℝ :=
  S.measure.real (D.L m i ∩ move S (P.height m) ⁻¹' B)

def slice (m i : ℕ) (B : Set X) (k : ℕ) : ℝ :=
  S.measure.real (D.L (m+1) (P.start m k + i) ∩ move S (P.height m) ⁻¹' B)

theorem last_slice (hi : i < P.height n) (hb : MeasurableSet B) :
    D.slice n i B (P.cuts n - 1) = D.test (n+1) i B := by
  let t := P.start n (P.cuts n - 1)
  have hle : i + t < P.height (n+1) := by rw [P.next_height]; unfold t; omega
  have he : move S (P.height n) ∘ move S t = move S (P.height (n+1)) := by
    funext x
    rw [Function.comp_apply,← move_add,P.next_height,add_comm]
  unfold slice test
  rw [← (move_preserves S t).measureReal_preimage
    ((D.meas _ _).inter ((move_preserves S _).measurable hb)).nullMeasurableSet,
    preimage_inter,add_comm (P.start n _) i,D.shift (n+1) i t hle,← preimage_comp,he]

theorem slice_weight {m : ℕ} (hm : n ≤ m) (hi : i < P.height n) (hd : d ≤ i)
    (ub : uniformOn P D.L n B) (hk : k < P.cuts m - 1) :
    D.slice m i B k =
      S.measure.real (D.L (m+1) 0) * D.label n i B (P.gap m k) := by
  have hi' := hi.trans_le (P.height_mono.monotone hm)
  have hmap := D.internal_move hi' hd hk
  unfold slice
  rw [D.uniform_test hi ub (P.gap m k)
    (fun x hx ↦ D.nested (by omega) hm (hmap hx)),D.measure_level (P.level_inside hi' (by omega))]

theorem test_rec {m : ℕ} (hm : n ≤ m) (hi : i < P.height n) (hd : d ≤ i)
    (hb : MeasurableSet B) (ub : uniformOn P D.L n B) :
    D.test m i B =
      S.measure.real (D.L (m+1) 0) *
        (∑ k ∈ Finset.range (P.cuts m - 1), D.label n i B (P.gap m k)) +
      D.test (m+1) i B := by
  have h := P.two m
  have hi' := hi.trans_le (P.height_mono.monotone hm)
  have he : D.test m i B = ∑ k : Fin (P.cuts m), D.slice m i B k.val := by
    unfold test slice
    rw [D.cut m i hi',iUnion_inter]
    apply measureReal_iUnion_fintype
    · exact fun k l hne ↦ (D.cut_disjoint hi' hne).mono inter_subset_left inter_subset_left
    · exact fun k ↦ (D.meas _ _).inter ((move_preserves S _).measurable hb)
    · exact fun k ↦ measure_ne_top _ _
  have hs : (∑ k ∈ Finset.range (P.cuts m), D.slice m i B k) =
      (∑ k ∈ Finset.range (P.cuts m - 1), D.slice m i B k) +
      D.slice m i B (P.cuts m - 1) := by
    simpa [Nat.sub_add_cancel (show 1 ≤ P.cuts m by omega)] using
      Finset.sum_range_succ (D.slice m i B) (P.cuts m - 1)
  rw [he,Fin.sum_univ_eq_sum_range (D.slice m i B),hs,D.last_slice hi' hb,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦ D.slice_weight hm hi hd ub (Finset.mem_range.mp hk)

end LightMixing.Rank.Data
end
end

/-! ## LightMixing.RankLevel -/

/-! # Computing every interior-level correlation exactly -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Topology Classical symmDiff

namespace LightMixing.Rank.Data

open ThreeCut

variable {X : Type*} [MeasurableSpace X] {S : Mixing.System Z X}
    {d : ℕ} {P : Plan d} (D : Data S P) {n i k : ℕ} {A B : Set X}

def prediction (b : Fin (d+1) → ℝ) (m : ℕ) : ℝ :=
  S.measure.real (D.L m 0) * ∑ j, P.weight m j * b j

theorem prediction_rec (b : Fin (d+1) → ℝ) (m : ℕ) :
    D.prediction b m =
      S.measure.real (D.L (m+1) 0) * (∑ k ∈ Finset.range (P.cuts m - 1), b (P.gap m k)) +
      D.prediction b (m+1) := by
  unfold prediction
  rw [D.cut_mass m,mul_comm (P.cuts m : ℝ),mul_assoc,P.average_rec,mul_add]

theorem prediction_zero (n i B) : Tendsto (D.prediction (D.label n i B)) atTop (𝓝 0) := by
  apply squeeze_zero _ _ D.base_vanish
  · intro m
    apply mul_nonneg measureReal_nonneg
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (P.weight_nonneg m j) (D.label_nonneg _ _ _ _)
  intro m
  apply mul_le_of_le_one_right measureReal_nonneg
  rw [← P.weight_sum m]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_of_le_one_right (P.weight_nonneg _ _) (D.label_upper _ _ _ _)

theorem test_zero (i B) : Tendsto (fun m ↦ D.test m i B) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) _ D.base_vanish
  filter_upwards [eventually_ge_atTop i] with m hm
  have hi := hm.trans_lt (P.height_gt m)
  exact (measureReal_mono inter_subset_left).trans (D.measure_level hi).le

theorem test_eq_prediction (hi : i < P.height n) (hd : d ≤ i)
    (hb : MeasurableSet B) (ub : uniformOn P D.L n B) :
    D.test n i B = D.prediction (D.label n i B) n := by
  let b := D.label n i B
  have he (m : ℕ) (hm : n ≤ m) :
      D.test m i B - D.prediction b m = D.test n i B - D.prediction b n := by
    induction m,hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [D.test_rec hm hi hd hb ub,D.prediction_rec b m] at ih
      exact (add_sub_add_left_eq_sub _ _ _).symm.trans ih
  have hl := (D.test_zero i B).sub (D.prediction_zero n i B)
  rw [sub_zero] at hl
  apply sub_eq_zero.mp
  exact tendsto_nhds_unique (tendsto_const_nhds.congr'
    ((eventually_ge_atTop n).mono fun m hm ↦ (he m hm).symm)) hl

theorem level_formula (hi : i < P.height n) (hd : d ≤ i)
    (hb : MeasurableSet B) (ub : uniformOn P D.L n B) :
    S.measure.real (D.L n i ∩ move S (P.height n) ⁻¹' B) =
      ∑ j, P.weight n j * S.measure.real (D.L n i ∩ S.act (back j) ⁻¹' B) := by
  change D.test n i B = _
  rw [D.test_eq_prediction hi hd hb ub,prediction,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [D.backward_test hi hd ub]
  ring

theorem level_uniform (hi : i < P.height n) (hd : d ≤ i) (ua : uniformOn P D.L n A)
    (hb : MeasurableSet B) (ub : uniformOn P D.L n B) :
    S.measure.real (D.L n i ∩ (A ∩ move S (P.height n) ⁻¹' B)) =
      ∑ j, P.weight n j * S.measure.real (D.L n i ∩ (A ∩ S.act (back j) ⁻¹' B)) := by
  by_cases h : ∃ x ∈ D.L n i, x ∈ A
  · obtain ⟨x,hx,hA⟩ := h
    have he : D.L n i ∩ A = D.L n i := inter_eq_self_of_subset_left
      (fun y hy ↦ (ua i hi x hx y hy).mp hA)
    simp only [← inter_assoc,he]
    exact D.level_formula hi hd hb ub
  have he : D.L n i ∩ A = ∅ := eq_empty_of_forall_notMem fun x hx ↦ h ⟨x,hx.1,hx.2⟩
  simp [← inter_assoc,he]

end LightMixing.Rank.Data
end
end

/-! ## LightMixing.RankApprox -/

/-! # Correlation control uniform over the support -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Topology Classical symmDiff

namespace LightMixing.Rank

open ThreeCut


variable {X : Type*} [MeasurableSpace X] {d : ℕ} {A B C D : Set X}

def Plan.time (P : Plan d) (n : ℕ) : Z := Multiplicative.ofAdd (P.height n : ℤ)

def corr (S : Mixing.System Z X) (k : Z) (A B : Set X) :=
  S.measure.real (A ∩ S.act k ⁻¹' B)

theorem corr_approx (S : Mixing.System Z X) (k : Z)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hc : MeasurableSet C) (hd : MeasurableSet D) :
    |corr S k A B - corr S k C D| ≤ S.measure.real (A ∆ C) + S.measure.real (B ∆ D) := by
  have h := (S.preserves k).measurable
  apply (abs_measureReal_sub_le_measureReal_symmDiff (μ := S.measure)
    (ha.inter (h hb)).nullMeasurableSet (hc.inter (h hd)).nullMeasurableSet).trans
  rw [← (S.preserves k).measureReal_preimage (hb.symmDiff hd).nullMeasurableSet]
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro x hx
  simp only [mem_symmDiff,mem_inter_iff,mem_preimage,mem_union] at hx ⊢
  tauto


theorem Plan.weighted_error (P : Plan d) (n : ℕ) (a b : Fin (d+1) → ℝ) {δ : ℝ}
    (h : ∀ j, |a j - b j| ≤ δ) :
    |(∑ j, P.weight n j * a j) - ∑ j, P.weight n j * b j| ≤ δ := by
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j, P.weight n j * δ := by
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_sub,abs_mul,abs_of_nonneg (P.weight_nonneg n j)]
      exact mul_le_mul_of_nonneg_left (h j) (P.weight_nonneg n j)
    _ = δ := by rw [← Finset.sum_mul,P.weight_sum,one_mul]

theorem interior_error (S : Mixing.System Z X) (A B : Set X) :
    |S.measure.real A - S.measure.real (B ∩ A)| ≤ S.measure.real Bᶜ := by
  rw [abs_of_nonneg (sub_nonneg.mpr (measureReal_mono inter_subset_right)),sub_le_iff_le_add]
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  exact fun x hx ↦ or_iff_not_imp_left.mpr (fun h ↦ ⟨not_not.mp h,hx⟩)

namespace Data

variable {S : Mixing.System Z X} {P : Plan d} (D : Data S P) {n : ℕ}

def inside (n : ℕ) (k : Z) (A B : Set X) :=
  S.measure.real (D.interior n d ∩ (A ∩ S.act k ⁻¹' B))

theorem inside_eq (n) (k : Z) (ha : MeasurableSet A) (hb : MeasurableSet B) :
    D.inside n k A B = ∑ i : Fin (P.height n - d),
      S.measure.real (D.L n (i.val+d) ∩ (A ∩ S.act k ⁻¹' B)) := by
  rw [inside,interior,iUnion_inter]
  exact measureReal_iUnion_fintype
    (fun i l h ↦ (D.interior_disjoint _ _ h).mono inter_subset_left inter_subset_left)
    (fun _ ↦ (D.meas _ _).inter (ha.inter ((S.preserves k).measurable hb)))

theorem formula_inside (ha : MeasurableSet A) (ua : uniformOn P D.L n A)
    (hb : MeasurableSet B) (ub : uniformOn P D.L n B) :
    D.inside n (P.time n) A B = ∑ j, P.weight n j * D.inside n (back j) A B := by
  simp_rw [fun k ↦ D.inside_eq n k ha hb,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ D.level_uniform (interior_bound i) (by omega) ua hb ub

theorem uniform_approx (ha : MeasurableSet A) (ua : uniformOn P D.L n A)
    (hb : MeasurableSet B) (ub : uniformOn P D.L n B) :
    |corr S (P.time n) A B - ∑ j, P.weight n j * corr S (back j) A B| ≤
      2 * S.measure.real (D.interior n d)ᶜ := by
  have h (k : Z) : |corr S k A B - D.inside n k A B| ≤ S.measure.real (D.interior n d)ᶜ :=
    interior_error S _ _
  have he := P.weighted_error n _ _ (fun j ↦ h (back j))
  rw [← D.formula_inside ha ua hb ub] at he
  rw [abs_le]
  constructor <;> linarith [abs_le.mp he,abs_le.mp (h (P.time n))]

end Data
end LightMixing.Rank
end
end

/-! ## LightMixing.RankGapSeries -/

/-! # Ordered internal gaps of every enclosing tower -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Topology Classical symmDiff

namespace LightMixing.Rank.Plan

open ThreeCut


variable {d : ℕ} (P : Plan d)

/-- Interleave k internal gaps from stage m between k+1 copies of the
old list of gaps. The omitted final boundary is never counted. -/
def interleave (m : ℕ) (L : List (Fin (d+1))) : ℕ → List (Fin (d+1))
  | 0 => L
  | k+1 => interleave m L k ++ (P.gap m k :: L)

def orderedGaps (n : ℕ) : ℕ → List (Fin (d+1))
  | 0 => []
  | k+1 => P.interleave (n+k) (orderedGaps n k) (P.cuts (n+k)-1)

theorem length_interleave (m L k) :
    (P.interleave m L k).length + 1 = (L.length + 1) * (k + 1) := by
  induction k with
  | zero => simp [interleave]
  | succ k ih =>
    rw [interleave,List.length_append,List.length_cons,Nat.mul_succ _ (k+1)]
    omega

theorem length_ordered (n k) : (P.orderedGaps n k).length + 1 = P.copies n k := by
  induction k with
  | zero => simp [orderedGaps]
  | succ k ih =>
    have := P.two (n+k)
    rw [orderedGaps,P.length_interleave,Nat.sub_add_cancel (by omega : 1 ≤ P.cuts (n+k)),
      ih,P.copies_succ]

theorem count_interleave (m L k j) :
    (P.interleave m L k).count j =
      L.count j * (k+1) + ((Finset.range k).filter fun i ↦ P.gap m i = j).card := by
  induction k with
  | zero => simp [interleave]
  | succ k ih =>
    rw [interleave,List.count_append,ih,Nat.mul_succ _ (k+1),Finset.range_add_one,
      Finset.filter_insert]
    by_cases h : P.gap m k = j
    · rw [ite_eq_left h,Finset.card_insert_of_notMem (by simp),h,List.count_cons_self]
      omega
    rw [ite_eq_right h,List.count_cons_of_ne h]
    omega

theorem count_ordered (n k j) :
    (P.orderedGaps n k).count j = P.gapCount n j k := by
  induction k with
  | zero => simp [orderedGaps,gapCount]
  | succ k ih =>
    have := P.two (n+k)
    rw [orderedGaps,P.count_interleave,Nat.sub_add_cancel (by omega : 1 ≤ P.cuts (n+k)),
      ih,gapCount]
    rfl

theorem ordered_limit (n j) :
    Tendsto (fun k ↦ ((P.orderedGaps n k).count j : ℝ) / P.copies n k)
      atTop (𝓝 (P.weight n j)) := by
  simp_rw [P.count_ordered,← P.freq_count]
  exact P.freq_limit n j

theorem weight_series (n j) : HasSum
    (fun k ↦ (P.count (n+k) j : ℝ) / P.copies n (k+1)) (P.weight n j) :=
  (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ P.term_nonneg n k j) _).mpr (P.freq_limit n j)

end LightMixing.Rank.Plan
end
end

/-! ## LightMixing.RankCorrelation -/

/-! # All rectangles and subsequences -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Topology Classical symmDiff

namespace LightMixing.Rank.Data

open ThreeCut

variable {X : Type*} [MeasurableSpace X] {S : Mixing.System Z X}
    {d : ℕ} {P : Plan d} (D : Data S P) {n i k : ℕ} {A B : Set X}


include D

theorem corr_error (ha : MeasurableSet A) (hb : MeasurableSet B) :
    Tendsto (fun n ↦ corr S (P.time n) A B - ∑ j, P.weight n j * corr S (back j) A B)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 8 := by positivity
  filter_upwards [D.approximate A ha _ he,D.approximate B hb _ he,
    (D.interior_vanish d).eventually (gt_mem_nhds he)] with n h₁ h₂ h₃
  obtain ⟨C,hc,uc,ac⟩ := h₁
  obtain ⟨E,hE,uE,bE⟩ := h₂
  have hm := D.uniform_approx hc uc hE uE
  have hh (k : Z) := corr_approx S k ha hb hc hE
  have hw := P.weighted_error n _ _ (fun j ↦ hh (back j))
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith [abs_le.mp (hh (P.time n)),abs_le.mp hm,abs_le.mp hw]

theorem corr_limit {u : ℕ → ℕ} {p : Fin (d+1) → ℝ}
    (hu : Tendsto u atTop atTop)
    (hp : ∀ j, Tendsto (fun n ↦ P.weight (u n) j) atTop (𝓝 (p j)))
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    Tendsto (fun n ↦ corr S (P.time (u n)) A B) atTop
      (𝓝 (∑ j, p j * corr S (back j) A B)) := by
  have hl := tendsto_finsetSum Finset.univ (fun j _ ↦ (hp j).mul_const (corr S (back j) A B))
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using
    (((D.corr_error ha hb).comp hu).add hl)

end LightMixing.Rank.Data
end
end

/-! ## LightMixing.RankOperator -/

/-! # Weak operator convergence along all convergent gap distributions -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Topology Classical symmDiff

namespace LightMixing.Rank.Data

open ThreeCut

variable {X : Type*} [MeasurableSpace X] {S : Mixing.System Z X}
    {d : ℕ} {P : Plan d} (D : Data S P) {n i k : ℕ} {A B : Set X}


variable {u : ℕ → ℕ} {p : Fin (d+1) → ℝ}
include D

theorem rectangles (hu : Tendsto u atTop atTop)
    (hp : ∀ j, Tendsto (fun n ↦ P.weight (u n) j) atTop (𝓝 (p j)))
    {q : Ultrafilter ℕ} (hq : (q : Filter ℕ) ≤ atTop) :
    FiniteRectangleLimit S (q.map (P.time ∘ u)) p (fun j ↦ S.act (back j)) := by
  intro A B ha hb
  rw [Ultrafilter.coe_map,tendsto_map'_iff]
  exact (D.corr_limit hu hp ha hb).mono_left hq

/-- The bounded-gap WOT formula, with no assumption of convergence away
from the chosen subsequence. -/
theorem wot (hu : Tendsto u atTop atTop)
    (hp : ∀ j, Tendsto (fun n ↦ P.weight (u n) j) atTop (𝓝 (p j)))
    (f g : Lp ℂ 2 S.measure) :
    Tendsto (fun n ↦ inner ℂ f (S.koopmanRep (P.time (u n)) g)) atTop
      (𝓝 (inner ℂ f (∑ j, p j • S.koopmanRep (back j) g))) := by
  rw [tendsto_iff_ultrafilter]
  intro q hq
  have ht := tendsto_ultrafilterOperator_coeff S.koopmanRep (q.map (P.time ∘ u)) f g
  rw [Ultrafilter.coe_map,Filter.tendsto_map'_iff,
    (D.rectangles hu hp hq).operator (fun j ↦ S.preserves (back j)) g] at ht
  exact ht

end LightMixing.Rank.Data
end
end

/-! ## LightMixing.RankSingle -/

/-! # Single spacers in any internal position -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Topology Classical symmDiff

namespace LightMixing.Rank

open ThreeCut


variable {P : Plan 1} {r : ℕ}

/-- The spacer may move from one gap to another at every stage. -/
def Single (P : Plan 1) (r : ℕ) : Prop :=
  3 ≤ r ∧ (∀ n, P.cuts n = r) ∧ ∀ n, ∃! k, k < P.cuts n - 1 ∧ P.gap n k = 1

namespace Single

variable (h : Single P r)
include h

theorem count_one (n) : P.count n 1 = 1 := by
  obtain ⟨k,hk,hu⟩ := h.2.2 n
  apply Finset.card_eq_one.mpr
  refine ⟨k,?_⟩
  ext l
  rw [Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
  exact ⟨hu l,fun he ↦ he.symm ▸ hk⟩

theorem freq_one (n m) :
    ((r:ℝ)-1) * P.freq n m 1 = ∑ j, P.freq n m j := by
  unfold Plan.freq
  rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  unfold Plan.term
  rw [← Finset.sum_div,P.sum_count,h.2.1,h.count_one,Nat.cast_one,mul_one_div]

theorem weights (n) : P.weight n 0 = ((r:ℝ)-2)/(r-1:ℝ) ∧
    P.weight n 1 = 1/(r-1:ℝ) := by
  have hr : (3:ℝ) ≤ r := by exact_mod_cast h.1
  have hm : ((r:ℝ)-1) * P.weight n 1 = ∑ j, P.weight n j := by
    apply tendsto_nhds_unique ((P.freq_limit n 1).const_mul ((r:ℝ)-1))
    exact (tendsto_finsetSum Finset.univ (fun j _ ↦ P.freq_limit n j)).congr'
      (Eventually.of_forall fun m ↦ (h.freq_one n m).symm)
  rw [P.weight_sum] at hm
  have hs := P.weight_sum n
  rw [Fin.sum_univ_two] at hs
  constructor <;> rw [eq_div_iff (by linarith : (r:ℝ)-1 ≠ 0)] <;> nlinarith

end Single

namespace Data

variable {X : Type*} [MeasurableSpace X] {S : Mixing.System Z X} (D : Data S P)
include D

theorem single_wot (h : Single P r) (f g : Lp ℂ 2 S.measure) :
    Tendsto (fun n ↦ inner ℂ f (S.koopmanRep (P.time n) g)) atTop
      (𝓝 (inner ℂ f ( (((r:ℝ)-2)/(r-1:ℝ)) • g +
        (1/(r-1:ℝ)) • S.koopmanRep (Multiplicative.ofAdd (-1 : ℤ)) g))) := by
  have he (j : Fin 2) (n : ℕ) : P.weight 0 j = P.weight n j := by
    rcases (show j = 0 ∨ j = 1 by omega) with h0|h1
    · rw [h0,(h.weights 0).1,(h.weights n).1]
    · rw [h1,(h.weights 0).2,(h.weights n).2]
  have ht := D.wot (u := id) (p := P.weight 0) tendsto_id
    (fun j ↦ tendsto_const_nhds.congr' (Eventually.of_forall (he j))) f g
  rw [Fin.sum_univ_two,(h.weights 0).1,(h.weights 0).2,
    show back (d := 1) 0 = 1 from rfl,
    show back (d := 1) 1 = Multiplicative.ofAdd (-1 : ℤ) from rfl] at ht
  simpa using ht

end Data
end LightMixing.Rank
end
end

/-! ## LightMixing.RankSupport -/

/-! # A positive finite polynomial limit and full support generation -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Topology Classical symmDiff

namespace LightMixing.Rank

open ThreeCut


variable {d : ℕ}

theorem Plan.subseq (P : Plan d) :
    ∃ (p : Fin (d+1) → ℝ) (u : ℕ → ℕ), StrictMono u ∧ (∀ j, 0 ≤ p j) ∧
      (∑ j, p j = 1) ∧ ∀ j, Tendsto (fun n ↦ P.weight (u n) j) atTop (𝓝 (p j)) := by
  let K : Fin (d+1) → Set ℝ := fun _ ↦ Icc 0 1
  have hc : IsCompact (univ.pi K) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hm (n : ℕ) : P.weight n ∈ univ.pi K := by
    intro j _
    refine ⟨P.weight_nonneg _ _,?_⟩
    exact (Finset.single_le_sum (f := P.weight n) (fun i _ ↦ P.weight_nonneg n i)
      (Finset.mem_univ j)).trans (P.weight_sum n).le
  obtain ⟨p,hp,u,hu,ht⟩ := hc.tendsto_subseq hm
  have hh := tendsto_pi_nhds.mp ht
  refine ⟨p,u,hu,fun j ↦ (hp j (mem_univ j)).1,?_,hh⟩
  have hlim := tendsto_finsetSum Finset.univ (fun j _ ↦ hh j)
  simp only [Function.comp_apply,P.weight_sum] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

theorem Plan.escapes (P : Plan d) : Tendsto P.time atTop cofinite := by
  have hi : Function.Injective P.time := by
    intro n m h
    have he := Multiplicative.ofAdd.injective h
    exact P.height_mono.injective (Int.ofNat_injective he)
  simpa only [Nat.cofinite_eq_atTop] using hi.tendsto_cofinite

namespace Data

variable {X : Type*} [MeasurableSpace X] {S : Mixing.System Z X} {P : Plan d} (D : Data S P)

include D

theorem polynomial : Exchange.PolynomialLimit S := by
  obtain ⟨p,u,hu,hp,h1,ht⟩ := P.subseq
  obtain ⟨q,hq⟩ := exists_ultrafilter_le (atTop : Filter ℕ)
  have he : q.map (P.time ∘ u) ∈ freeUltrafilters Z := by
    change (q.map (P.time ∘ u) : Filter Z) ≤ cofinite
    rw [Ultrafilter.coe_map]
    exact (P.escapes.comp hu.tendsto_atTop).mono_left hq
  exact Exchange.polynomial_of_rectangles _ he Finset.univ p (fun j ↦ -(j.val : ℤ))
    (fun j _ ↦ hp j) h1 (D.rectangles hu.tendsto_atTop ht hq)

/-- The class C witness uses powers of the original action. Support
generation follows from freeness, even when some limiting weights vanish. -/
theorem generalized_chacon [MeasurableSpace.CountablySeparated X] :
    Exchange.PolynomialLimit S ∧ S.IsSupportGenerated (freeUltrafilters Z) := by
  refine ⟨D.polynomial,?_⟩
  obtain ⟨p,hp,F,a,ha,hs,h⟩ := D.polynomial
  have hne : F.Nonempty := Finset.nonempty_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  exact lemma5_1 S D.free hp F hne a ha h

end Data
end LightMixing.Rank
end
end

/-! ## LightMixing.RankChacon -/

/-! # Generalized Chacon constructions -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Topology Classical symmDiff

namespace LightMixing.Rank

open ThreeCut


variable {d : ℕ}

def Plan.proportion (P : Plan d) (n : ℕ) (j : Fin (d+1)) :=
  ∑' k, (P.count (n+k) j : ℝ) / P.copies n (k+1)

theorem Plan.proportion_eq (P : Plan d) : P.proportion = P.weight :=
  funext fun n ↦ funext fun j ↦ (P.weight_series n j).tsum_eq

namespace Data

variable {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
  {S : Mixing.System Z X} {P : Plan d} (D : Data S P)

include D

/-- Section 5, generalized Chacon constructions. For any schedule of cuts
and bounded internal spacers the displayed series gives the actual gap
frequencies. Every cluster point yields the indicated operator limit. -/
theorem bounded_gaps :
    (∀ n j, Tendsto (fun k ↦ ((P.orderedGaps n k).count j : ℝ) / P.copies n k)
      atTop (𝓝 (P.proportion n j))) ∧
    (∀ n, ∑ j, P.proportion n j = 1) ∧
    (∀ (u : ℕ → ℕ) (p : Fin (d+1) → ℝ), Tendsto u atTop atTop →
      (∀ j, Tendsto (fun n ↦ P.proportion (u n) j) atTop (𝓝 (p j))) →
      ∀ f g : Lp ℂ 2 S.measure,
        Tendsto (fun n ↦ inner ℂ f (S.koopmanRep (P.time (u n)) g)) atTop
          (𝓝 (inner ℂ f (∑ j, p j • S.koopmanRep (back j) g)))) ∧
    Exchange.PolynomialLimit S ∧ S.IsSupportGenerated (freeUltrafilters Z) := by
  rw [P.proportion_eq]
  exact ⟨P.ordered_limit,P.weight_sum,fun _ _ hu hp ↦ D.wot hu hp,D.generalized_chacon⟩

end Data
end LightMixing.Rank
end
end
