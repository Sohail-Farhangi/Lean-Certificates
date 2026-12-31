module

public import PMix.Rich
public import PMix.WalkDrift
public import PMix.Trials

/-! # Uniform log expansion for the free law on a rich dictionary -/
@[expose] public section
noncomputable section
open Matrix MeasureTheory PMix.Window PMix.Tree Finset Filter BoundedContinuousFunction
open scoped Matrix
namespace PMix.Tree.Dictionary
variable {ι : Type*} [Fintype ι]

def iid (P : Dictionary ι) : Trials ι := ⟨fun _ ↦ P.free,fun _ i ↦ (P.pos i).le,fun _ ↦ P.total⟩

end PMix.Tree.Dictionary

namespace PMix.Wedge.Rich
variable {k : ℕ} {δ : ℝ} {ι : Type*} [Fintype ι] {A : ι → Square k}
  (h : Rich A δ) (P : Dictionary ι)

def walk (h : Rich A δ) (P : Dictionary ι) : WalkLaw ι (Flag k δ) :=
  ⟨P.free,P.pos,P.total,fun i ↦ advance (h.adm i),fun i ↦ advance_cont (h.adm i)⟩

def reward (h : Rich A δ) (P : Dictionary ι) : Flag k δ →ᵇ ℝ :=
  (h.walk P).combine (fun i ↦ increment (A i)) (fun i ↦ increment_cont (h.adm i))

theorem drift_sum (n j : ℕ) (x : Flag k δ) :
    P.iid.ev j n (fun w ↦ increment (multiply A w) x) =
      ∑ t ∈ Finset.range n, (((h.walk P).op)^[t] (h.reward P)) x := by
  induction n generalizing j x with
  | zero =>
    change Real.log (flux 1 x.1.1 x.1.2) = _
    rw [flux,vecMul_one,vecMul_one,x.2.1.unit,x.2.1.total_one,div_one,Real.log_one,
      range_zero,sum_empty]
  | succ n ih =>
    rw [Trials.ev,Finset.sum_range_succ']
    have he (i : ι) :
        P.iid.ev (j+1) n (fun w ↦ increment (multiply A (i :: w)) x) =
          increment (A i) x + ∑ t ∈ Finset.range n,
            (((h.walk P).op)^[t] (h.reward P)) (advance (h.adm i) x) := by
      rw [← ih (j+1),← P.iid.const (j+1) n (increment (A i) x),← Trials.add]
      exact P.iid.congr fun w _ ↦ increment_mul (h.adm i) (Admissible.words h.adm w) x
    simp only [he,mul_add,sum_add_distrib,mul_sum,Function.iterate_succ_apply']
    rw [sum_comm (s := univ) (t := Finset.range n),add_comm]
    rfl

include h in
theorem uniform :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, ∀ j (x : Flag k δ),
      n * a ≤ P.iid.ev j n (fun w ↦ increment (multiply A w) x) := by
  have hs (μ : ProbabilityMeasure (Flag k δ)) (he : (h.walk P).push μ = μ) :
      0 < ∫ z, h.reward P z ∂μ := by
    rw [reward,WalkLaw.integrate]
    exact h.positive (fun _ ↦ rfl) he
  obtain ⟨a,ha,hg⟩ := (h.walk P).eventual (h.reward P) hs
  refine ⟨a,ha,?_⟩
  filter_upwards [hg] with n hn j x
  rw [h.drift_sum P]
  exact hn x

end PMix.Wedge.Rich
