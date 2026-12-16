module
public import Katznelson.UniformOrbits

/-! Binary cylinder counts on arbitrary translates, with no typical-point exception. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


open scoped BoundedContinuousFunction

def cluster (Y : Binary) (F : Finset ℤ) (w : Bits) : Set Y.states :=
  {x | ∀ k ∈ F, x.val k = w k}

theorem cluster_clopen (Y : Binary) (F : Finset ℤ) (w : Bits) :
    IsClopen (cluster Y F w) := by
  have h (k : ℤ) : IsClopen {x : Y.states | x.val k = w k} := by
    have hc : Continuous (fun x : Y.states => x.val k) :=
      (continuous_apply k).comp continuous_subtype_val
    exact ⟨(isClosed_discrete {w k}).preimage hc,(isOpen_discrete {w k}).preimage hc⟩
  unfold cluster
  simp only [Set.ofPred_forall]
  exact ⟨isClosed_iInter fun i => isClosed_iInter fun _ => (h i).1,
    isOpen_biInter_finset fun i _ => (h i).2⟩

def probe (Y : Binary) (F : Finset ℤ) (w : Bits) : Y.states →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨(cluster Y F w).indicator (fun _ => 1),
      (cluster_clopen Y F w).continuous_indicator continuous_const⟩

open Classical in
def hits (y : Bits) (F : Finset ℤ) (w : Bits) (a : ℤ) (N : ℕ) :=
  (Finset.range N).filter fun i : ℕ => ∀ k ∈ F, y (k+(a+i)) = w k

theorem evaluate (Y : Binary) (F : Finset ℤ) (w : Bits) (x : Y.states) (a : ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range n, probe Y F w (Y.act i (Y.act a x))) =
      ((hits x.val F w a n).card : ℝ) := by
  classical
  let p : ℕ → Prop := fun i => ∀ k ∈ F, x.val (k+(a+i)) = w k
  let _ : DecidablePred p := Classical.decPred p
  have h (i : ℕ) : probe Y F w (Y.act i (Y.act a x)) = if p i then (1:ℝ) else 0 := by
    rw [← Y.act.add,add_comm]
    change (cluster Y F w).indicator (fun _ => (1 : ℝ)) (Y.act (a+i) x) = _
    by_cases hp : p i
    · rw [ite_eq_left hp,indicator_of_mem (show Y.act (a+i) x ∈ cluster Y F w from hp)]
    · rw [ite_eq_right hp,indicator_of_notMem (show Y.act (a+i) x ∉ cluster Y F w from hp)]
  simp_rw [h]
  rw [Finset.sum_boole]
  unfold hits
  congr 2
  ext i
  simp [p]


def frequencies (y : Bits) : Prop :=
  ∀ F : Finset ℤ, ∀ w : Bits, ∃ d : ℝ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ a : ℤ,
      |((hits y F w a (n+1)).card : ℝ) / ((n:ℝ)+1) - d| < ε

theorem strict_frequencies {Y : Binary} (h : Y.Strict) (x : Y.states) :
    frequencies x.val := by
  obtain ⟨μ,_,hu⟩ := h
  intro F w
  refine ⟨∫ z, probe Y F w z ∂(μ : Measure Y.states),fun ε he => ?_⟩
  filter_upwards [uniform_sums hu (probe Y F w) he] with n hn
  intro a
  have hy := hn (Y.act a x)
  rw [evaluate] at hy
  rw [div_eq_mul_inv,mul_comm]
  exact hy

end Katznelson.Paper
end
