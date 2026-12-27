module
public import Revision.DGShape
public import Revision.TMotion
public import Mathlib.Data.Finsupp.Encodable

/-! A fixed odometer, infinitely many copies of each twin, and a countable set of central targets. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


def drum : Periods where
  T := fun i => 4*(i+1).factorial
  pos := fun i => by have := Nat.factorial_pos (i+1); positivity
  start := by decide
  grow := by
    apply strictMono_nat_of_lt_succ
    intro i
    apply Nat.mul_lt_mul_of_pos_left _ (by decide)
    rw [Nat.factorial_succ (i+1)]
    exact lt_mul_of_one_lt_left (Nat.factorial_pos _) (by omega)
  nested := fun h => Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_factorial (by omega))

abbrev Base := drum.Base
abbrev Slot := ℕ × ℕ
abbrev Pool := (i : Slot) → Twin (i.1+2)
abbrev Fiber (n : ℕ) := Fin n → Pool
abbrev X (n : ℕ) := Base × Fiber n
abbrev Token := Slot →₀ ℤ

scoped instance baseMetric : MetricSpace Base := metrizableSpaceMetric Base
scoped instance fiberMetric : MetricSpace Pool := metrizableSpaceMetric Pool
scoped instance mm (n : ℕ) : MetricSpace (Motion (X n)) := metrizableSpaceMetric _

def sign (d : Token) : Pool := fun i => pivot (i.1+2) ^ (d i)

theorem ctr (d : Token) (x : Pool) : sign d * x = x * sign d := funext fun i =>
  (Commute.zpow_left (show Commute (pivot (i.1+2)) (x i) from pivot_central _) (d i)).eq

@[simp] theorem sign_zero : sign 0 = 1 := by ext1; simp [sign]
@[simp] theorem sign_add (d e : Token) : sign (d+e) = sign d * sign e := by
  ext1; simp [sign,zpow_add]
@[simp] theorem sign_neg (d : Token) : sign (-d) = (sign d)⁻¹ := by
  ext1; simp [sign,zpow_neg]

theorem finite_order (d : Token) : ∃ m : ℕ, 2 ≤ m ∧ sign d ^ m = 1 := by
  let k (i : Slot) := (i.1+2)*(i.1+2+1)
  have hp : 0 < ∏ i ∈ d.support, k i := prod_pos (fun i _ => by unfold k; positivity)
  refine ⟨2*(∏ i ∈ d.support, k i),by omega,funext fun i => ?_⟩
  rw [Pi.pow_apply,sign]
  by_cases h : i ∈ d.support
  · obtain ⟨a,ha⟩ := dvd_mul_of_dvd_right (dvd_prod_of_mem k h) 2
    rw [ha,pow_mul,← zpow_natCast _ (k i),← zpow_mul,mul_comm (d i),zpow_mul,zpow_natCast]
    simp [k,pivot_pow]
  simp [Finsupp.notMem_support_iff.mp h]

theorem count_tokens : Countable Token := inferInstance
theorem compact_tower (n : ℕ) : CompactSpace (X n) := inferInstance
theorem connected (n : ℕ) : PathConnectedSpace (Fiber n) := inferInstance
theorem count_maps (n : ℕ) : SecondCountableTopology (Motion (X n)) := by
  have : SecondCountableTopology (X n) := inferInstance
  have : SecondCountableTopology C(X n,X n) := inferInstance
  exact Motion.emb.secondCountableTopology

end Katznelson.Stack
end
