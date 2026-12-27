module
public import Revision.Gaps

/-! Uniform comparison with Haar at one fixed residue, independent of the starting point. -/
@[expose] public section
noncomputable section
namespace Katznelson.Drive
open Finset
open scoped Tower.Chain
open Set TopologicalSpace Filter Topology
variable {G : Type} [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
variable [TwoSided G]
open CompactGrid MeasureTheory
namespace Scheme
variable (C : Scheme G)

def trial (F : C.X → ℝ) (j : ℕ) (p : C.X) :=
  mean (fun l => F (C.system (C.gap j l) p))

def baseline (F : C.X → ℝ) (j : ℕ) (v : ZMod (C.P.T j)) :=
  ∫ u, F (C.P.point v.val,u) ∂law

theorem trial_cont {F : C.X → ℝ} (hF : Continuous F) (j : ℕ) :
    Continuous (C.trial F j) := by
  unfold trial mean
  exact continuous_finsetSum _ fun l _ => continuous_const.mul (hF.comp (C.system.cont (C.gap j l)))

def Control (F : C.X → ℝ) (j : ℕ) (ε : ℝ) :=
  ∀ p q : C.X, C.P.coord j p.1 = C.P.coord j q.1 → dist p.2 q.2 ≤ C.e j →
    |F p - F q| ≤ ε

omit [TwoSided G] in
theorem control {F : C.X → ℝ} (hF : Continuous F) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, C.Control F j ε := by
  obtain ⟨k,hk⟩ := C.P.window hF he C.dec.antitone C.small
  filter_upwards [eventually_ge_atTop k] with j hj
  exact fun p q hp hq => (hk p q (C.P.lower hj hp) (hq.trans (C.dec.antitone hj))).le

theorem compare_avg {F : C.X → ℝ} (hF : Continuous F) {B ε : ℝ}
    (hb : ∀ p, |F p| ≤ B) (he : 0 ≤ ε) {j : ℕ}
    (hg : C.Control F j ε) (x : ℤ) (v : G) :
    |C.trial F j (C.P.point x,v) - C.baseline F j (x : ZMod (C.P.T j))| ≤
      ε + C.cost j*(2*B) := by
  let f (u : G) := F (C.P.point ((x : ZMod (C.P.T j)).val),u)
  have hc : Continuous f := hF.comp (continuous_const.prodMk continuous_id)
  let g (l : Fin (C.B j).R.m) := F (C.system (C.gap j l) (C.P.point x,v))
  let a := C.premul j x
  let b := C.postmul j x v
  have hk (l : Fin (C.B j).R.m) (y : G)
      (hy : dist ((C.B j).R.h (x+C.gap j l)) y < C.cost j) :
      |g l - f (a*y*b)| ≤ ε := by
    refine hg _ _ ?_ (C.gap_error _ _ _ _ _ hy)
    rw [C.gap_same]
    exact (C.P.realize j (C.P.point x)).symm
  have ht := coupled_bound (lt_of_lt_of_le (by decide : 0 < 2) (C.B j).R.long)
    ((C.B j).R.sample x) g (fun y => f (a*y*b))
    (hc.comp ((continuous_const.mul continuous_id).mul continuous_const)) (fun _ => hb _)
    (fun _ => hb _) he hk
  have : (law (G:=G)).IsHaarMeasure := by unfold law; infer_instance
  have : (law (G:=G)).IsMulRightInvariant := by
    constructor
    intro z
    let μ : Measure G := law
    have hg : Measurable (fun x : G => x*z) := measurable_id.mul measurable_const
    have h₁ : IsProbabilityMeasure (μ.map (· * z)) := ⟨by rw [Measure.map_apply hg MeasurableSet.univ,preimage_univ,measure_univ]⟩
    have h₂ : μ.IsHaarMeasure := this
    have he := Measure.isMulInvariant_eq_smul_of_compactSpace (μ.map (· * z)) μ
    have hh := congrArg (fun ν : Measure G => ν Set.univ) he
    simp only [Measure.smul_apply,measure_univ,ENNReal.smul_def,smul_eq_mul,mul_one,ENNReal.one_eq_coe] at hh
    exact he.trans (by rw [← hh,one_smul])
  rw [integral_mul_left_eq_self (fun z => f (z*b)), integral_mul_right_eq_self] at ht
  exact ht

theorem estimate {F : C.X → ℝ} (hF : Continuous F) {B ε : ℝ}
    (hb : ∀ p, |F p| ≤ B) (he : 0 ≤ ε) {j : ℕ}
    (hg : C.Control F j ε) (p : C.X) :
    |C.trial F j p - C.baseline F j (C.P.coord j p.1)| ≤ ε + C.cost j*(2*B) := by
  obtain ⟨x,v⟩ := p
  have ha : Continuous (fun b => C.baseline F j (C.P.coord j b)) :=
    (continuous_of_discreteTopology (f := C.baseline F j)).comp (C.P.coord_cont j)
  exact C.P.dense.induction_on x (isClosed_le
    ((((C.trial_cont hF j).comp (continuous_id.prodMk (continuous_const (y:=v)))).sub ha).abs)
    continuous_const) (fun t => C.compare_avg hF hb he hg t v)

end Scheme

end Katznelson.Drive
end
