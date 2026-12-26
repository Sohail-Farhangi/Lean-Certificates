module

public import IET.OneLetterMetric
public import IET.Hilbert
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Ring

/-! # Exclusion of one-letter charts

Restrict a good interval tending to the whole base to the fixed middle
three quarters, after dropping an initial segment of the sequence. The
tower over the middle half retains positive area and admits common
returns at all fixed multiples of the roof.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace IET.OneLetter

/-- Data needed from one good branch. The unit-coordinate base has
origin u 0 in the original interval and scale a. The translations
below the roof are encoded by the origins u j. -/
structure Tower (T : ℝ → ℝ) where
  J : Set ℝ
  a : ℝ
  ha : 0 < a
  h : ℕ
  u : ℕ → ℝ
  e : ℝ
  level : ∀ j < h, ∀ y ∈ Ioo (1/8 : ℝ) (7/8),
    T^[j] (u 0 + a*y) = u j + a*y
  inside : ∀ j < h, ∀ y ∈ Ioo (1/8 : ℝ) (7/8), u j + a*y ∈ Ico (0 : ℝ) 1
  arrival : ∀ y ∈ Ioo (1/8 : ℝ) (7/8), T^[h] (u 0 + a*y) ∈ J
  first : ∀ j, 0 < j → j < h → ∀ y ∈ Ioo (1/8 : ℝ) (7/8), T^[j] (u 0 + a*y) ∉ J
  shift : ∀ y ∈ Ioo (1/8 : ℝ) (7/8), T^[h] (u 0 + a*y) = u 0 + a*(y+e)

variable {T : ℝ → ℝ}

namespace Tower

variable (b : Tower T)

/-- The middle half of level j. -/
def strip (j : ℕ) := Ioo (b.u j + b.a*(1/4)) (b.u j + b.a*(3/4))

/-- The portion of the tower retained for common returns. -/
def block : Set ℝ := ⋃ j ∈ Finset.range b.h, b.strip j

theorem block_measurable : MeasurableSet b.block :=
  MeasurableSet.biUnion (Set.to_countable _) fun _ _ => measurableSet_Ioo

theorem strip_param {j : ℕ} {x : ℝ} (hx : x ∈ b.strip j) :
    ∃ y ∈ Ioo (1/4 : ℝ) (3/4), x = b.u j + b.a*y := by
  have ha := b.ha
  refine ⟨(x-b.u j)/b.a, ⟨(lt_div_iff₀ ha).mpr ?_, (div_lt_iff₀ ha).mpr ?_⟩, ?_⟩
  · linarith [hx.1]
  · linarith [hx.2]
  · rw [mul_div_cancel₀ _ ha.ne']
    ring

theorem good {y : ℝ} (hy : y ∈ Ioo (1/4 : ℝ) (3/4)) : y ∈ Ioo (1/8 : ℝ) (7/8) :=
  ⟨by linarith [hy.1], by linarith [hy.2]⟩

theorem disjoint_of_lt {i j : ℕ} (hij : i < j) (hj : j < b.h) :
    Disjoint (b.strip i) (b.strip j) := by
  apply disjoint_left.mpr
  intro x hxi hxj
  obtain ⟨y, hy, ey⟩ := b.strip_param hxi
  obtain ⟨z, hz, ez⟩ := b.strip_param hxj
  have hei := b.level i (hij.trans hj) _ (good hy)
  have hej := b.level j hj _ (good hz)
  apply b.first (b.h - j + i) (by omega) (by omega) _ (good hy)
  rw [Function.iterate_add_apply, hei, ← ey, ez, ← hej, ← Function.iterate_add_apply,
    Nat.sub_add_cancel hj.le]
  exact b.arrival z (good hz)

theorem pairwise : PairwiseDisjoint (↑(Finset.range b.h) : Set ℕ) b.strip := by
  intro i hi j hj hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact b.disjoint_of_lt h (Finset.mem_range.mp hj)
  · exact (b.disjoint_of_lt h (Finset.mem_range.mp hi)).symm

theorem strip_mass {j : ℕ} (hj : j < b.h) :
    (volume.restrict (Ico (0 : ℝ) 1)).real (b.strip j) = b.a / 2 := by
  have hsub : b.strip j ⊆ Ico (0 : ℝ) 1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := b.strip_param hx
    exact b.inside j hj y (good hy)
  rw [measureReal_restrict_apply (show MeasurableSet (b.strip j) from measurableSet_Ioo), inter_eq_self_of_subset_left hsub]
  unfold strip
  rw [Real.volume_real_Ioo_of_le (by linarith [b.ha])]
  ring

theorem block_mass :
    (volume.restrict (Ico (0 : ℝ) 1)).real b.block = b.a * b.h / 2 := by
  unfold block
  rw [measureReal_biUnion_finset b.pairwise (fun _ _ => measurableSet_Ioo),
    Finset.sum_congr rfl (fun j hj => b.strip_mass (Finset.mem_range.mp hj)),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- For all fixed multiples staying in the good interval, the deviation
from the identity is the number of returns times the physical shift. -/
theorem displacement (k : ℕ) (hk : (k : ℝ) * |b.e| < 1/8) {x : ℝ} (hx : x ∈ b.block) :
    T^[k * b.h] x = x + b.a * ((k : ℝ) * b.e) := by
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
  obtain ⟨y, hy, rfl⟩ := b.strip_param hxj
  have hyi (i : ℕ) (hi : i ≤ k) : y + (i : ℝ) * b.e ∈ Ioo (1/8 : ℝ) (7/8) := by
    have he : |(i : ℝ) * b.e| < 1/8 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (abs_nonneg _)).trans_lt hk
    obtain ⟨hl, hu⟩ := abs_lt.mp he
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hit (i : ℕ) (hi : i ≤ k) :
      T^[i * b.h] (b.u 0 + b.a*y) = b.u 0 + b.a*(y+(i : ℝ)*b.e) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hi' := (Nat.le_succ _).trans hi
      rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih hi',
        b.shift _ (hyi i hi'), Nat.cast_succ]
      ring
  have hj' := Finset.mem_range.mp hj
  rw [← b.level j hj' _ (good hy), ← Function.iterate_add_apply, Nat.add_comm,
    Function.iterate_add_apply, hit k le_rfl, b.level j hj' _ (hyi k le_rfl), b.level j hj' _ (good hy)]
  ring

end Tower

/-- The one-letter case of the chart argument. There is no separate
assumption that the roof escapes or that the tower levels are disjoint:
the former follows from the scaled height and the latter from first return. -/
theorem no_decay_of_chart (hT : Ergodic T (volume.restrict (Ico (0 : ℝ) 1)))
    (B : ℕ → Tower T) (ha : Tendsto (fun n => (B n).a) atTop (𝓝 0))
    (he : Tendsto (fun n => (B n).e) atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r)
    (harea : Tendsto (fun n => (B n).a * (B n).h) atTop (𝓝 r)) :
    NoDecay (Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) T hT.toMeasurePreserving) := by
  have hh : Tendsto (fun n => (B n).h) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    have hsmall : Tendsto (fun n => (B n).a * (k : ℝ)) atTop (𝓝 0) := by
      simpa using ha.mul_const (k : ℝ)
    filter_upwards [hsmall.eventually (gt_mem_nhds (half_pos hr)),
      harea.eventually (lt_mem_nhds (half_lt_self hr))] with n hn hm
    exact Nat.cast_le.mp (le_of_mul_le_mul_left (hn.trans hm).le (B n).ha)
  refine no_decay_of_common_returns (A := fun n => (B n).block)
    hT (fun n => (B n).block_measurable) ?_ hh ?_
  · intro hz
    simp_rw [Tower.block_mass] at hz
    exact (half_pos hr).ne' (tendsto_nhds_unique (harea.div_const 2) hz)
  · intro k δ hδ
    have hunit : Tendsto (fun n => (k : ℝ) * |(B n).e|) atTop (𝓝 0) := by
      simpa using he.abs.const_mul (k : ℝ)
    have hphys : Tendsto (fun n => |(B n).a * ((k : ℝ) * (B n).e)|) atTop (𝓝 0) := by
      simpa using (ha.mul (he.const_mul (k : ℝ))).abs
    filter_upwards [hunit.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/8)),
      hphys.eventually (gt_mem_nhds hδ)] with n hu hp
    refine Eventually.of_forall fun x hx => ?_
    rw [(B n).displacement k hu hx, Real.dist_eq, add_sub_cancel_left]
    exact hp

end IET.OneLetter
end
