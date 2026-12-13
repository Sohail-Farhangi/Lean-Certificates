module
public import Szemeredi.GraphTests
public import Szemeredi.ArrayCylinder
public import Mathlib.Probability.UniformOn

/-!
# Natural upper density and the two-sided shift

We count the positive integers from 1 through N. A signed translate is
tested in the integers, so a negative index cannot wrap around to zero.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Classical Topology

namespace Szemeredi.ClassicalNat

def frequency (B : Set ℕ) (N : ℕ) : ℝ :=
  (((Finset.Icc 1 N).filter (· ∈ B)).card : ℝ) / N

def upperDensity (B : Set ℕ) : ℝ := limsup (frequency B) atTop

def subtract (B : Set ℕ) (n : ℤ) : Set ℕ :=
  {h | (h : ℤ) + n ∈ (Nat.cast : ℕ → ℤ) '' B}

abbrev Space := ℤ → Bool

def event : Set Space := {x | x 0 = true}

def move (n : ℤ) (x : Space) : Space := fun i => x (i+n)

def shift : Equiv.Perm Space where
  toFun := move 1
  invFun := move (-1)
  left_inv x := by funext i; simp [move]
  right_inv x := by funext i; simp [move]

theorem move_continuous (n : ℤ) : Continuous (move n) :=
  continuous_pi fun _ => continuous_apply _

theorem event_clopen : IsClopen event :=
  (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply (0 : ℤ))

theorem shift_power (n : ℤ) : ⇑(shift ^ n : Equiv.Perm Space) = move n := by
  induction n using Int.induction_on with
  | zero => funext x i; simp [move]
  | succ n ih =>
    funext x i
    rw [zpow_add_one]
    change ((shift ^ (n : ℤ) : Equiv.Perm Space) (move 1 x)) i = _
    rw [show (shift ^ (n : ℤ) : Equiv.Perm Space) (move 1 x) = move n (move 1 x) from congrFun ih _]
    simp [move,add_assoc]
  | pred n ih =>
    funext x i
    rw [zpow_sub_one]
    change ((shift ^ (-(n : ℤ)) : Equiv.Perm Space) (move (-1) x)) i = _
    rw [show (shift ^ (-(n : ℤ)) : Equiv.Perm Space) (move (-1) x) = move (-n : ℤ) (move (-1) x)
      from congrFun ih _]
    simp [move,sub_eq_add_neg,add_assoc]

def name (B : Set ℕ) (h : ℕ) : Space :=
  fun n => decide ((h : ℤ) + n ∈ (Nat.cast : ℕ → ℤ) '' B)

theorem name_succ (B : Set ℕ) (h : ℕ) : shift (name B h) = name B (h+1) := by
  funext n
  change name B h (n+1) = _
  have ht : (h : ℤ) + (n+1) = ↑(h+1 : ℕ) + n := by omega
  simp only [name,ht]

theorem name_event (B : Set ℕ) : name B ⁻¹' event = B := by
  ext h
  simp [name,event]

theorem name_pattern (B : Set ℕ) {I : Type*} (n : I → ℤ) :
    name B ⁻¹' (⋂ i, (shift ^ n i : Equiv.Perm Space) ⁻¹' event) =
      ⋂ i, subtract B (n i) := by
  ext h
  simp [shift_power,event,move,name,subtract]

theorem frequency_nonneg (B : Set ℕ) (N : ℕ) : 0 ≤ frequency B N := by
  unfold frequency
  positivity

theorem frequency_le (B : Set ℕ) (N : ℕ) : frequency B N ≤ 1 := by
  have hc := Finset.card_filter_le (Finset.Icc 1 N) (· ∈ B)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  rcases N.eq_zero_or_pos with rfl | h
  · simp [frequency]
  exact (div_le_one (by exact_mod_cast h : (0 : ℝ) < N)).mpr (by exact_mod_cast hc)

theorem bounded (B : Set ℕ) (l : Filter ℕ) :
    IsBoundedUnder (· ≤ ·) l (frequency B) :=
  ⟨1,eventually_map.mpr (Eventually.of_forall (frequency_le B))⟩

theorem cobounded (B : Set ℕ) (l : Filter ℕ) [l.NeBot] :
    IsCoboundedUnder (· ≤ ·) l (frequency B) :=
  IsBoundedUnder.isCoboundedUnder_le
    (show IsBoundedUnder (· ≥ ·) l (frequency B) from
      ⟨0,eventually_map.mpr (Eventually.of_forall (frequency_nonneg B))⟩)

theorem selecting (B : Set ℕ) :
    ∃ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ atTop ∧
      Tendsto (frequency B) (p : Filter ℕ) (𝓝 (upperDensity B)) := by
  obtain ⟨s,hs,ht⟩ := exists_seq_tendsto_limsup (cobounded B atTop) (bounded B atTop)
  refine ⟨Ultrafilter.of (map s atTop),(Ultrafilter.of_le _).trans ht,?_⟩
  exact (tendsto_map'_iff.mpr hs).mono_left (Ultrafilter.of_le _)

end Szemeredi.ClassicalNat
