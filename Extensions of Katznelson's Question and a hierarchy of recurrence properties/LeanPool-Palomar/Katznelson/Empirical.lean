module
public import Katznelson.Mixtures
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Long averages of translates of arbitrary laws. The starting law
may depend on the length of the interval. -/
@[expose] public section
noncomputable section
namespace Katznelson.System
open MeasureTheory TopologicalSpace Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : System X)

def translates (μ : ProbabilityMeasure X) (n : ℕ) := μ.map (T n)

theorem trans_step (μ : ProbabilityMeasure X) (n : ℕ) :
    (T.translates μ n).map (T 1) = T.translates μ (n+1) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,translates,translates,
    ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (T.cont _).measurable (T.cont _).measurable]
  congr 1
  ext x
  simp only [Function.comp_apply, ← T.add, Nat.cast_add, Nat.cast_one,add_comm]

def orbitLaw (μ : ProbabilityMeasure X) (n : ℕ) : ProbabilityMeasure X :=
  mix (Finset.range (n+1)) (by simp) (T.translates μ)

theorem orbit_delta (μ : ProbabilityMeasure X) (n : ℕ) (g : X →ᵇ ℝ) :
    (∫ x, g x ∂((T.orbitLaw μ n).map (T 1) : Measure X)) -
      (∫ x, g x ∂(T.orbitLaw μ n : Measure X)) =
    ((n:ℝ)+1)⁻¹ * ((∫ x, g x ∂(T.translates μ (n+1) : Measure X)) -
      ∫ x, g x ∂(T.translates μ 0 : Measure X)) := by
  unfold orbitLaw
  rw [mix_map _ _ (T.cont _).measurable,mix_integral,mix_integral]
  simp only [T.trans_step, Finset.card_range,Nat.cast_add,Nat.cast_one]
  rw [← mul_sub,← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_range_sub (fun i => ∫ x, g x ∂(T.translates μ i : Measure X)) n.succ)

theorem orbit_invariant {μ : ProbabilityMeasure X} (h : μ.map (T 1) = μ) :
    T.InvariantLaw μ := by
  have hnat (n : ℕ) : T.translates μ n = μ := by
    induction n with
    | zero =>
      have he : T ((0 : ℕ) : ℤ) = id := by simp only [Nat.cast_zero]; exact funext T.zero
      apply ProbabilityMeasure.toMeasure_injective
      rw [translates,ProbabilityMeasure.toMeasure_map,he,Measure.map_id]
    | succ n ih => rw [← T.trans_step,ih,h]
  intro j
  refine ⟨(T.cont j).measurable,?_⟩
  rcases le_total 0 j with hj|hj
  · lift j to ℕ using hj
    exact congrArg ProbabilityMeasure.toMeasure (hnat j)
  have hn : (μ : Measure X).map (T (-j)) = μ := by
    convert congrArg ProbabilityMeasure.toMeasure (hnat (-j).toNat) using 1
    rw [translates, ProbabilityMeasure.toMeasure_map, Int.toNat_of_nonneg (by omega)]
  calc
    _ = ((μ : Measure X).map (T (-j))).map (T j) := by rw [hn]
    _ = _ := by
      rw [Measure.map_map (T.cont _).measurable (T.cont _).measurable,
        show T j ∘ T (-j) = id from funext (T.cancel' j),Measure.map_id]

variable [MetrizableSpace X]

theorem weak_invariant (ρ : ℕ → ProbabilityMeasure X) {μ : ProbabilityMeasure X}
    {φ : ℕ → ℕ} (hp : Tendsto φ atTop atTop)
    (hw : Tendsto (fun n => T.orbitLaw (ρ (φ n)) (φ n)) atTop (𝓝 μ)) :
    T.InvariantLaw μ := by
  apply T.orbit_invariant
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  have hw' := ((ProbabilityMeasure.continuous_map (T.cont 1)).tendsto μ).comp hw
  have hd := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw' g).sub
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw g)
  refine sub_eq_zero.mp (tendsto_nhds_unique hd ?_)
  have hb (ν : ProbabilityMeasure X) : ‖∫ x, g x ∂(ν : Measure X)‖ ≤ ‖g‖ := by
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
      (μ := (ν : Measure X)) (f := g) (ae_of_all _ fun x => g.norm_coe_le_norm x)
  refine squeeze_zero_norm (a := fun n => ((φ n : ℝ)+1)⁻¹ * (‖g‖ + ‖g‖)) ?_ ?_
  · intro n
    simp only [Function.comp_apply,orbit_delta,norm_mul,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < ((φ n : ℝ)+1)⁻¹)]
    gcongr
    exact (abs_sub _ _).trans (add_le_add (hb _) (hb _))
  · have h' : Tendsto (fun n => (φ n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
        (tendsto_natCast_atTop_iff.mpr hp)
    simpa only [zero_mul,Function.comp_apply] using (tendsto_inv_atTop_zero.comp h').mul_const (‖g‖ + ‖g‖)

theorem weak_limit [CompactSpace X] (ρ : ℕ → ProbabilityMeasure X) :
    ∃ μ, T.InvariantLaw μ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => T.orbitLaw (ρ (φ n)) (φ n)) atTop (𝓝 μ) := by
  have : SeparableSpace X := inferInstance
  obtain ⟨μ,_,φ,hφ,hw⟩ := isCompact_univ.tendsto_subseq
    (x := fun n => T.orbitLaw (ρ n) n) (fun _ => mem_univ _)
  exact ⟨μ,T.weak_invariant ρ hφ.tendsto_atTop hw,φ,hφ,hw⟩

theorem invariant_exists [CompactSpace X] [Nonempty X] : ∃ μ, T.InvariantLaw μ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨μ,hμ,_⟩ := T.weak_limit (fun _ => point x)
  exact ⟨μ,hμ⟩

theorem ergodic_exists [CompactSpace X] [Nonempty X] : ∃ μ, T.ErgodicLaw μ := by
  obtain ⟨μ,hμ⟩ := T.invariant_exists
  obtain ⟨ν,_,hν⟩ := T.select_ergodic _ T.law_closed.isCompact ⟨μ,hμ⟩ (fun _ h => h)
    (fun _ h _ hp ha hi i => restrictedLaw_preserving hp ha (h i) (hi i))
  exact ⟨ν,hν⟩

end Katznelson.System
end
