module
public import Witness.Separable

/-! Write the operator limit using exactly the positive-time filter
of the manuscript; simultaneously give a sequence witnessing rigidity. -/
@[expose] public section
noncomputable section
namespace Witness
open Filter MeasureTheory Mixing
open scoped InnerProductSpace Topology
variable {X : Type*} [MeasurableSpace X] {S : Set ℕ} {T : Dyn X} {J : X → X}

theorem UnboundedTimes.infinite (hs : UnboundedTimes S) : S.Infinite := by
  intro hf
  obtain ⟨b,hb⟩ := hf.bddAbove
  obtain ⟨n,hn,hg⟩ := hs.2 b
  exact hg.not_ge (hb hn)

theorem UnboundedTimes.sequence (hs : UnboundedTimes S) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ (∀ i, r i ∈ S) ∧ Tendsto r atTop (via S) := by
  choose f hf hg using hs.2
  let a := Nat.rec (motive := fun _ => ℕ) (f 0) (fun _ x => f x)
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun i => hg (a i)
  have hm : ∀ i, a i ∈ S := by
    rintro (_|i)
    · exact hf _
    · exact hf _
  exact ⟨a,ha,hm,tendsto_inf.mpr ⟨ha.tendsto_atTop,
    tendsto_principal.mpr (.of_forall hm)⟩⟩

theorem atTime_via (S : Set ℕ) : Tendsto atTime (via S) (times S) := by
  refine tendsto_inf.mpr ⟨?_,tendsto_principal.mpr ?_⟩
  · have h := atTime_inj.tendsto_cofinite
    rw [Nat.cofinite_eq_atTop] at h
    exact h.mono_left inf_le_left
  · exact via_iff.mpr ⟨0,fun n _ hn => ⟨n,hn,rfl⟩⟩

theorem atTime_pow (n : ℕ) : atTime n = step ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [atTime_add,ih,pow_succ]; rfl

/-- Equation (1.4) as scalar weak-operator tests for all complex L² vectors. -/
theorem equation_1_4 (h : WeakFlip T J S) (x y : Lp ℂ 2 T.measure) :
    Tendsto (fun n : ℕ => ⟪x,(T.koopmanRep step ^ n) y⟫_ℂ) (via S)
      (𝓝 ⟪x,pull h.preserves h.twice ((5/8 : ℂ) • y +
        (3/16 : ℂ) • (T.koopmanRep step y + (T.koopmanRep step)⁻¹ y))⟫_ℂ) := by
  have hu := (h.equation x y).comp (atTime_via S)
  simpa only [Function.comp_def,atTime_pow,map_pow,average,map_inv] using hu

theorem FlipLimit.rigidity (h : FlipLimit T J S) {r : ℕ → ℕ}
    (hr : Tendsto r atTop (via S)) (x : Lp ℂ 2 T.measure) :
    Tendsto (fun i => (T.koopmanRep step ^ (2*r i)) x) atTop (𝓝 x) := by
  simpa only [Function.comp_def,atTime_pow,map_pow] using (h.rigid x).comp hr

end Witness
