module
public import Katznelson.Average

/-! Every invariant law integrates a test on any finite odometer
coordinate by the same uniform mean. -/
@[expose] public section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin
open MeasureTheory Finset
open scoped ENNReal
namespace Chain
variable (C : Chain) {μ ν : ProbabilityMeasure C.omegaSpace}

theorem integrable {F : C.omegaSpace → ℝ} (hF : Continuous F) :
    Integrable F (μ : Measure C.omegaSpace) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem invariant_shift (hμ : C.system.InvariantLaw μ) (s : ℤ)
    (f : C.omegaSpace → ℝ) :
    (∫ p, f (C.system s p) ∂(μ : Measure C.omegaSpace)) =
      ∫ p, f p ∂(μ : Measure C.omegaSpace) :=
  (hμ s).integral_comp (C.system.homeo s).measurableEmbedding f

theorem trial_integral (hμ : C.system.InvariantLaw μ) (j : ℕ) {F : C.Names → ℝ}
    (hF : Continuous F) :
    (∫ p, C.trial F j p.val ∂(μ : Measure C.omegaSpace)) =
      ∫ p, F p.val ∂(μ : Measure C.omegaSpace) := by
  let g := fun p : C.omegaSpace => F p.val
  have hg : Continuous g := hF.comp continuous_subtype_val
  let m := (C.E j).H.m
  let a : ℝ := 1/(m:ℝ)
  let f (l : Fin m) (p : C.omegaSpace) := a*g (C.system (C.gap j l) p)
  have hi (l : Fin m) : Integrable (f l) (μ : Measure C.omegaSpace) :=
    C.integrable (continuous_const.mul (hg.comp (C.system.cont _)))
  change (∫ p, ∑ l, f l p ∂(μ : Measure C.omegaSpace)) = ∫ p, g p ∂(μ : Measure C.omegaSpace)
  rw [integral_finsetSum _ (fun l _ => hi l)]
  simp only [f,integral_const_mul,C.invariant_shift hμ,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_assoc,a,mul_one_div]
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) (C.E j).H.long
  rw [div_self (by positivity),one_mul]

theorem residue_integral (hμ : C.system.InvariantLaw μ) (j : ℕ)
    (g : ZMod (C.A j).T → ℝ) :
    (C.A j).T * (∫ p, g (p.val.1 j) ∂(μ : Measure C.omegaSpace)) = ∑ z, g z := by
  let f (z : ZMod (C.A j).T) (p : C.omegaSpace) := g (p.val.1 j + z)
  have hi (z) : Integrable (f z) (μ : Measure C.omegaSpace) :=
    C.integrable ((continuous_of_discreteTopology (f := fun u => g (u+z))).comp
      ((continuous_apply j).comp continuous_subtype_val.fst))
  have h (z : ZMod (C.A j).T) :
      (∫ p, f z p ∂(μ : Measure C.omegaSpace)) =
      ∫ p, g (p.val.1 j) ∂(μ : Measure C.omegaSpace) := by
    rw [← C.invariant_shift hμ z.val (fun p => g (p.val.1 j))]
    simp only [system,System.Restricted,shift,Int.cast_natCast,ZMod.natCast_zmod_val,f]
  have he (p : C.omegaSpace) : ∑ z, f z p = ∑ z, g z :=
    Equiv.sum_comp (Equiv.addLeft (p.val.1 j)) g
  have hv := integral_finsetSum (μ := (μ : Measure C.omegaSpace)) univ (f := f)
    (fun z _ => hi z)
  simp_rw [he,h] at hv
  simpa [ZMod.card] using hv.symm

theorem transfer_int (hμ : C.system.InvariantLaw μ) {F : C.Names → ℝ}
    (hF : Continuous F) {B ε : ℝ} (hb : ∀ p, |F p| ≤ B) (he : 0 ≤ ε) {j : ℕ}
    (hg : ∀ p q : C.Names, C.Match j p q → |F p - F q| ≤ ε) :
    |(∫ p, F p.val ∂(μ : Measure C.omegaSpace)) -
      (∫ p, C.baseline F j (p.val.1 j) ∂(μ : Measure C.omegaSpace))| ≤ ε+C.cost j*(2*B) := by
  let H := fun p : C.omegaSpace => C.baseline F j (p.val.1 j)
  let G := fun p : C.omegaSpace => C.trial F j p.val
  have hi : Integrable H (μ : Measure C.omegaSpace) :=
    C.integrable ((continuous_of_discreteTopology (f := C.baseline F j)).comp
      ((continuous_apply j).comp continuous_subtype_val.fst))
  have hi' : Integrable G (μ : Measure C.omegaSpace) :=
    C.integrable ((C.trial_cont hF j).comp continuous_subtype_val)
  rw [← C.trial_integral hμ j hF,← integral_sub hi' hi]
  apply abs_integral_le_integral_abs.trans
  have hx := integral_mono (hi'.sub hi).abs
    (integrable_const (ε+C.cost j*(2*B))) (fun p => C.estimate hF hb he hg p)
  simpa using hx

end Chain

end Katznelson.Tower
end
