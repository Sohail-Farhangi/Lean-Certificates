module
public import Revision.TBalance
public import Revision.TSample

/-! Integrating grids and cyclic residues against any invariant probability. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


open MeasureTheory CompactGrid Sampler
scoped instance tankMeas (n : ℕ) : MeasurableSpace (X n) := borel (X n)
scoped instance tankBorel (n : ℕ) : BorelSpace (X n) := ⟨rfl⟩

variable {n : ℕ} {g : Motion (X n)}
abbrev Run (g : Motion (X n)) := Paper.action g.home
theorem run_nat (g : Motion (X n)) (l : ℕ) (x : X n) : Run g l x = (g^l).home x := by
  change (g.home ^ (l:ℤ)) x = _
  rw [zpow_natCast]
  rfl

theorem at_base (h : Tri g (drum.point 1)) (l : ℕ) (x : X n) :
    (Run g l x).1 = drum.shift l x.1 := by
  rw [run_nat,(h.pow l).1]
  have he := map_nsmul drum.point l (1:ℤ)
  simp only [nsmul_eq_mul,mul_one] at he
  rw [← he]
  rfl

variable {μ : ProbabilityMeasure (X n)}

theorem int_grid (hμ : (Run g).InvariantLaw μ) (F : C(X n,ℝ)) (j m : ℕ) (hm : 0 < m) :
    (∫ x, grid g F j m x ∂(μ : Measure (X n))) = ∫ x, F x ∂(μ : Measure (X n)) := by
  let f := fun l : Fin m => fun x => F (Run g (l.val*drum.T j : ℕ) x)
  have hh (l : Fin m) : Continuous (f l) := F.continuous.comp ((Run g).cont _)
  have hi (l : Fin m) : (∫ x, f l x ∂(μ : Measure (X n))) = ∫ x, F x ∂(μ : Measure (X n)) :=
    (hμ _).integral_comp ((Run g).homeo _).measurableEmbedding F
  unfold grid
  simp only [← run_nat]
  rw [integral_mean f (fun i => (hh i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  simp only [hi,mean_const hm]

theorem int_base (h : Tri g (drum.point 1)) (hμ : (Run g).InvariantLaw μ)
    (j : ℕ) (w : ZMod (drum.T j) → ℝ) :
    (drum.T j) * (∫ x, w (drum.coord j x.1) ∂(μ : Measure (X n))) = ∑ z, w z := by
  let f (z : ZMod (drum.T j)) (p : X n) := w (drum.coord j p.1 + z)
  have hi (z) : Integrable (f z) (μ : Measure (X n)) :=
    ((show Continuous (f z) from (continuous_of_discreteTopology (f := fun u => w (u+z))).comp
      ((drum.coord_cont j).comp continuous_fst)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hh (z : ZMod (drum.T j)) :
      (∫ p, f z p ∂(μ : Measure (X n))) =
      ∫ p, w (drum.coord j p.1) ∂(μ : Measure (X n)) := by
    rw [← (hμ z.val).integral_comp ((Run g).homeo z.val).measurableEmbedding
      (fun p => w (drum.coord j p.1))]
    simp only [at_base h,Periods.move,add_comm,Int.cast_natCast,ZMod.natCast_zmod_val,f]
  have he (p : X n) : ∑ z, f z p = ∑ z, w z :=
    Equiv.sum_comp (Equiv.addLeft (drum.coord j p.1)) w
  have hv := integral_finsetSum (μ := (μ : Measure (X n))) univ (f := f) (fun z _ => hi z)
  simp_rw [he,hh] at hv
  simpa [ZMod.card] using hv.symm

end Katznelson.Stack
end
