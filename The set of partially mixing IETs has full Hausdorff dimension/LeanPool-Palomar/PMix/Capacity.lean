module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.List.Induction
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Algebra.Monoid

/-! # Unit flows from lower bounds for finite cuts (§6.4)

Letters are appended on the right. A forbidden vertex is simply given
capacity zero. First compute the cheapest cuts up to a finite depth. The
costs decrease with depth, so we can pass to their infima and split mass
proportionally to the limiting child capacities. This avoids extracting a
subsequence of finite flows.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace PMix.Tree

variable {A : Type*} [Fintype A]

/-- A complete finite cut below `w` either stops at `w`, or cuts every
child subtree. The last argument records the sum of the capacities. -/
inductive CutCost (cap : List A → ℝ) : List A → ℝ → Prop
  | here (w : List A) : CutCost cap w (cap w)
  | split (w : List A) (c : A → ℝ) (hc : ∀ a, CutCost cap (w ++ [a]) (c a)) :
      CutCost cap w (∑ a, c a)

/-- A law on finite prefixes, normalized at the empty prefix. -/
structure UnitFlow (cap : List A → ℝ) where
  mass : List A → ℝ
  root : mass [] = 1
  nonneg : ∀ w, 0 ≤ mass w
  bound : ∀ w, mass w ≤ cap w
  split : ∀ w, mass w = ∑ a, mass (w ++ [a])

variable (cap : List A → ℝ)

/-- Minimum cut cost when at most `n` further symbols may be read. -/
def minCost : ℕ → List A → ℝ
  | 0, w => cap w
  | n + 1, w => min (cap w) (∑ a, minCost n (w ++ [a]))

theorem minCost_is_cut (n : ℕ) (w : List A) : CutCost cap w (minCost cap n w) := by
  induction n generalizing w with
  | zero => exact .here w
  | succ n ih =>
    rw [minCost]
    rcases le_total (cap w) (∑ a, minCost cap n (w ++ [a])) with h | h
    · rw [min_eq_left h]
      exact .here w
    · rw [min_eq_right h]
      exact .split _ _ fun a => ih (w ++ [a])

theorem minCost_antitone (w : List A) : Antitone fun n => minCost cap n w := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing w with
  | zero => exact min_le_left _ _
  | succ n ih =>
    rw [minCost, minCost]
    exact min_le_min le_rfl (Finset.sum_le_sum fun a _ => ih (w ++ [a]))

variable {cap}

/-- The capacity left at a node at infinite depth. -/
def available (cap : List A → ℝ) (w : List A) : ℝ := ⨅ n, minCost cap n w

theorem minCost_nonneg (hcap : ∀ w, 0 ≤ cap w) (n : ℕ) (w : List A) : 0 ≤ minCost cap n w := by
  induction n generalizing w with
  | zero => exact hcap w
  | succ n ih =>
    exact le_min (hcap w) (Finset.sum_nonneg fun a _ => ih (w ++ [a]))

theorem available_le (hcap : ∀ w, 0 ≤ cap w) (w : List A) (n : ℕ) :
    available cap w ≤ minCost cap n w :=
  ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact minCost_nonneg hcap m w⟩ n

theorem available_nonneg (hcap : ∀ w, 0 ≤ cap w) (w : List A) : 0 ≤ available cap w :=
  le_ciInf fun n => minCost_nonneg hcap n w

theorem tendsto_minCost (hcap : ∀ w, 0 ≤ cap w) (w : List A) :
    Tendsto (fun n => minCost cap n w) atTop (𝓝 (available cap w)) :=
  tendsto_atTop_ciInf (minCost_antitone cap w)
    ⟨0, by rintro _ ⟨n, rfl⟩; exact minCost_nonneg hcap n w⟩

theorem available_le_children (hcap : ∀ w, 0 ≤ cap w) (w : List A) :
    available cap w ≤ ∑ a, available cap (w ++ [a]) := by
  have hlim : Tendsto (fun n => ∑ a, minCost cap n (w ++ [a])) atTop
      (𝓝 (∑ a, available cap (w ++ [a]))) :=
    tendsto_finsetSum _ fun a _ => tendsto_minCost hcap (w ++ [a])
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n => ?_
  exact (available_le hcap w (n + 1)).trans (min_le_right _ _)

/-- The proportional splitting rule, with division by zero interpreted as
zero. A vertex whose children have total available mass zero receives zero. -/
def splitMass (m : ℝ) (v : A → ℝ) (a : A) : ℝ := (m / ∑ b, v b) * v a

theorem splitMass_bounds {m : ℝ} {v : A → ℝ} (hm : 0 ≤ m)
    (hv : ∀ a, 0 ≤ v a) (hle : m ≤ ∑ a, v a) (a : A) :
    0 ≤ splitMass m v a ∧ splitMass m v a ≤ v a := by
  have hsum : 0 ≤ ∑ b, v b := hm.trans hle
  refine ⟨mul_nonneg (div_nonneg hm hsum) (hv a), ?_⟩
  exact mul_le_of_le_one_left (hv a) (div_le_one_of_le₀ hle hsum)

theorem sum_splitMass {m : ℝ} {v : A → ℝ} (hm : 0 ≤ m) (hle : m ≤ ∑ a, v a) :
    ∑ a, splitMass m v a = m := by
  unfold splitMass
  rw [← Finset.mul_sum]
  rcases eq_or_ne (∑ a, v a) 0 with h | h
  · rw [h, mul_zero]
    exact hm.antisymm (hle.trans_eq h)
  · exact div_mul_cancel₀ _ h

def distribute (cap : List A → ℝ) : List A → ℝ :=
  List.reverseRec (motive := fun _ => ℝ) 1
    (fun w a m => splitMass m (fun b => available cap (w ++ [b])) a)

theorem distribute_nil : distribute cap [] = 1 := by
  simp [distribute]

theorem distribute_child (w : List A) (a : A) :
    distribute cap (w ++ [a]) =
      splitMass (distribute cap w) (fun b => available cap (w ++ [b])) a := by
  simp [distribute]

theorem distribute_bounds (hcap : ∀ w, 0 ≤ cap w) (hroot : 1 ≤ available cap [])
    (w : List A) : 0 ≤ distribute cap w ∧ distribute cap w ≤ available cap w := by
  induction w using List.reverseRecOn with
  | nil => rw [distribute_nil]; exact ⟨zero_le_one, hroot⟩
  | append_singleton w a ih =>
    rw [distribute_child]
    exact splitMass_bounds ih.1 (fun b => available_nonneg hcap (w ++ [b]))
      (ih.2.trans (available_le_children hcap w)) a

/-- Finite cuts of cost at least one guarantee an infinite unit flow. -/
def unitFlowOfCuts (hcap : ∀ w, 0 ≤ cap w) (hcut : ∀ c, CutCost cap [] c → 1 ≤ c) :
    UnitFlow cap := by
  have hroot : 1 ≤ available cap [] := le_ciInf fun n => hcut _ (minCost_is_cut cap n [])
  have hd := distribute_bounds hcap hroot
  refine ⟨distribute cap, distribute_nil, fun w => (hd w).1,
    fun w => (hd w).2.trans (available_le hcap w 0), ?_⟩
  intro w
  simp only [distribute_child]
  exact (sum_splitMass (hd w).1 ((hd w).2.trans (available_le_children hcap w))).symm

/-- Conversely, a unit flow certifies the cost of each finite cut. -/
theorem UnitFlow.le_cut (ν : UnitFlow cap) {w : List A} {c : ℝ} (hc : CutCost cap w c) :
    ν.mass w ≤ c := by
  induction hc with
  | here w => exact ν.bound w
  | split w c _ ih =>
    rw [ν.split w]
    exact Finset.sum_le_sum fun a _ => ih a

theorem exists_unitFlow_iff (hcap : ∀ w, 0 ≤ cap w) :
    Nonempty (UnitFlow cap) ↔ ∀ c, CutCost cap [] c → 1 ≤ c := by
  refine ⟨?_, fun h => ⟨unitFlowOfCuts hcap h⟩⟩
  rintro ⟨ν⟩ c hc
  exact ν.root ▸ ν.le_cut hc

end PMix.Tree
