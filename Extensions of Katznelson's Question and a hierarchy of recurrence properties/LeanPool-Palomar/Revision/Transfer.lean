module
public import Revision.Averages
public import Katznelson.Integration

/-! Invariant laws see each residue uniformly. Integrating the moving-grid estimate. -/
@[expose] public section
noncomputable section
namespace Katznelson.Drive
open Finset
open scoped Tower.Chain
open Set TopologicalSpace Filter Topology
variable {G : Type} [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
open MeasureTheory CompactGrid
variable [TwoSided G]
namespace Scheme
variable (C : Scheme G)

variable {μ : ProbabilityMeasure C.X}

omit [TwoSided G] in
theorem integrable {F : C.X → ℝ} (hF : Continuous F) :
    Integrable F (μ : Measure C.X) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem invariant_shift (hμ : C.system.InvariantLaw μ) (s : ℤ)
    (f : C.X → ℝ) :
    (∫ p, f (C.system s p) ∂(μ : Measure C.X)) =
      ∫ p, f p ∂(μ : Measure C.X) :=
  (hμ s).integral_comp (C.system.homeo s).measurableEmbedding f

theorem trial_integral (hμ : C.system.InvariantLaw μ) (j : ℕ) {F : C.X → ℝ}
    (hF : Continuous F) :
    (∫ p, C.trial F j p ∂(μ : Measure C.X)) =
      ∫ p, F p ∂(μ : Measure C.X) := by
  let g := fun p : C.X => F p
  have hg : Continuous g := hF
  let m := (C.B j).R.m
  let a : ℝ := 1/(m:ℝ)
  let f (l : Fin m) (p : C.X) := a*g (C.system (C.gap j l) p)
  have hi (l : Fin m) : Integrable (f l) (μ : Measure C.X) :=
    C.integrable (continuous_const.mul (hg.comp (C.system.cont _)))
  change (∫ p, ∑ l, f l p ∂(μ : Measure C.X)) = ∫ p, g p ∂(μ : Measure C.X)
  rw [integral_finsetSum _ (fun l _ => hi l)]
  simp only [f,integral_const_mul,C.invariant_shift hμ,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_assoc,a,mul_one_div]
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) (C.B j).R.long
  rw [div_self (by positivity),one_mul]

theorem residue_integral (hμ : C.system.InvariantLaw μ) (j : ℕ)
    (g : ZMod (C.P.T j) → ℝ) :
    (C.P.T j) * (∫ p, g (C.P.coord j p.1) ∂(μ : Measure C.X)) = ∑ z, g z := by
  let f (z : ZMod (C.P.T j)) (p : C.X) := g (C.P.coord j p.1 + z)
  have hi (z) : Integrable (f z) (μ : Measure C.X) :=
    C.integrable ((continuous_of_discreteTopology (f := fun u => g (u+z))).comp
      ((C.P.coord_cont j).comp continuous_fst))
  have h (z : ZMod (C.P.T j)) :
      (∫ p, f z p ∂(μ : Measure C.X)) =
      ∫ p, g (C.P.coord j p.1) ∂(μ : Measure C.X) := by
    rw [← C.invariant_shift hμ z.val (fun p => g (C.P.coord j p.1))]
    simp only [system,Periods.move,add_comm,Int.cast_natCast,ZMod.natCast_zmod_val,f]
  have he (p : C.X) : ∑ z, f z p = ∑ z, g z :=
    Equiv.sum_comp (Equiv.addLeft (C.P.coord j p.1)) g
  have hv := integral_finsetSum (μ := (μ : Measure C.X)) univ (f := f)
    (fun z _ => hi z)
  simp_rw [he,h] at hv
  simpa [ZMod.card] using hv.symm

theorem transfer_int (hμ : C.system.InvariantLaw μ) {F : C.X → ℝ}
    (hF : Continuous F) {B ε : ℝ} (hb : ∀ p, |F p| ≤ B) (he : 0 ≤ ε) {j : ℕ}
    (hg : C.Control F j ε) :
    |(∫ p, F p ∂(μ : Measure C.X)) -
      (∫ p, C.baseline F j (C.P.coord j p.1) ∂(μ : Measure C.X))| ≤ ε+C.cost j*(2*B) := by
  let H := fun p : C.X => C.baseline F j (C.P.coord j p.1)
  let G := fun p : C.X => C.trial F j p
  have hi : Integrable H (μ : Measure C.X) :=
    C.integrable ((continuous_of_discreteTopology (f := C.baseline F j)).comp
      ((C.P.coord_cont j).comp continuous_fst))
  have hi' : Integrable G (μ : Measure C.X) :=
    C.integrable (C.trial_cont hF j)
  rw [← C.trial_integral hμ j hF,← integral_sub hi' hi]
  apply abs_integral_le_integral_abs.trans
  have hx := integral_mono (hi'.sub hi).abs
    (integrable_const (ε+C.cost j*(2*B))) (fun p => C.estimate hF hb he hg p)
  simpa using hx



end Scheme

end Katznelson.Drive
end
