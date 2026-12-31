module

public import PCoeff.LineageWeights
public import PMix.MaskSignal
public import PMix.MaskApproach

/-! # Convergence of chart signals on compatible phases -/
@[expose] public section
noncomputable section

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


open PMix.Twist.Hull
variable {J : ProbabilityMeasure Graph} {k : ℕ → ℕ} {f : Graph → ℝ} {F : ℕ → Graph → ℝ}


def signal (u : U.states ω) (f : Graph → ℝ) (p : (A.Frame u).Air) : ℂ :=
  f ((A.Frame u).snapshot p.2)

theorem signal_meas (h : Mask f) (u : U.states ω) : Measurable (A.signal u f) :=
  Complex.continuous_ofReal.measurable.comp
    (h.meas.comp ((A.Frame u).snapshot_emb.measurable.comp measurable_snd))

theorem signal_bound (h : Mask f) (u : U.states ω) (p : (A.Frame u).Air) :
    ‖A.signal u f p‖ ≤ 1 := by
  rw [signal,Complex.norm_real,Real.norm_eq_abs]
  exact h.bound _

theorem intrinsic_prob (u : U.states ω) (J : ProbabilityMeasure Graph) :
    IsProbabilityMeasure (A.intrinsic u J) := by
  constructor
  rw [intrinsic,Measure.map_apply (A.Frame u).mdecode MeasurableSet.univ,preimage_univ,measure_univ]

theorem signal_good (h : Mask f) (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val))
    (hj : Tendsto (fun j ↦ seen U ω (b j) (k j)) atTop (𝓝 J))
    (ρ : Measure (Book (n+2))) [IsProbabilityMeasure ρ] :
    Admissible (ρ.prod (A.intrinsic u J)) (A.Frame u).ride (A.Frame u).engine (A.signal u f) := by
  have : IsProbabilityMeasure (A.intrinsic u J) := A.intrinsic_prob u J
  exact ⟨fun q ↦ (MeasurePreserving.id _).prod (A.intrinsic_preserves hbig hb hj q),
    (A.Frame u).engine_one,A.signal_meas h u,A.signal_bound h u⟩

def score (u : U.states ω) (f : Graph → ℝ) (p : Book (n+2) × Graph) (q : ℚ) :=
  act (A.Frame u).ride (A.Frame u).engine q (A.signal u f) (p.1,(A.Frame u).snapBack p.2)

theorem score_eval {z : Book (n+2)} {u : U.states ω} (hz : (A.Frame u).Sings z) (p : Graph) (q : ℚ) :
    A.score u f (z,p) q = z (A.crossThen u q p.1) * conj (z (A.crossThen u q p.2)) *
      f (A.motion u q p) := by
  rw [score,act,Sheet.engine,ite_eq_left hz]
  rfl

theorem score_meas (h : Mask f) (u : U.states ω) (q : ℚ) :
    Measurable (fun p ↦ A.score u f p q) :=
  (((A.Frame u).engine_one q).1.mul ((A.signal_meas h u).comp
    ((A.Frame u).ride_meas q))).comp (measurable_id.prodMap (A.Frame u).mdecode)

theorem score_bound (h : Mask f) (u : U.states ω) (p : Book (n+2) × Graph) (q : ℚ) :
    ‖A.score u f p q‖ ≤ 1 := by
  rw [score,act,norm_mul,((A.Frame u).engine_one q).2,one_mul]
  exact A.signal_bound h u _

end Admitted
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


open PMix.Twist.Hull
variable {J : ProbabilityMeasure Graph} {k : ℕ → ℕ} {f : Graph → ℝ} {F : ℕ → Graph → ℝ}


theorem tendsto_read {d : ℕ} {Z : ℕ → Book d} {z : Book d} {a : ℕ → Count d}
    {c : Count d} (hz : Tendsto Z atTop (𝓝 z)) (ha : Tendsto a atTop (𝓝 c)) :
    Tendsto (fun j ↦ Z j (a j)) atTop (𝓝 (z c)) := by
  have he : ∀ᶠ j in atTop, a j = c := ha ((isOpen_discrete {c}).mem_nhds rfl)
  exact (tendsto_pi_nhds.mp hz c).congr' (he.mono fun j hj ↦ congrArg (Z j) hj.symm)

theorem score_approach (h : Masks J b F f) (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val))
    (hj : Tendsto (fun j ↦ seen U ω (b j) (k j)) atTop (𝓝 J))
    (q : ℚ) (hq : 0 ≤ q) :
    ∀ᵐ p ∂(J : Measure Graph), ∀ z : Book (n+2), (A.Frame u).Sings z →
      Weak.Approaches (fun j x ↦ weighted U ω (b j) (F (b j)) x q)
        (fun x ↦ A.score u f x q) (z,p) := by
  have hq' : 0 ≤ (q : ℝ) := by exact_mod_cast hq
  have hc := A.cross_approach hq' hbig hb
  have he := A.approach hq' hbig hb
  have hm := A.both hb hj
  filter_upwards [hm.fst.quasiMeasurePreserving.ae hc,hm.snd.quasiMeasurePreserving.ae hc,
    hm.fst.quasiMeasurePreserving.ae he,hm.snd.quasiMeasurePreserving.ae he,
    (A.invariant hq' hbig hb hj).quasiMeasurePreserving.ae h.approach] with p ca cb ma mb mv
  intro z hz
  apply Weak.by_seq
  intro a ha Z hZ
  rw [A.score_eval hz]
  have hm' : Weak.Approaches (march U ω q ∘ b) (A.motion u q) p :=
    Weak.Approaches.pair (p := p) ma mb
  have ht := hm'.comp (ha.prodMk hZ.snd_nhds)
  have hr := mv.comp (ha.prodMk ht)
  have h₁ := tendsto_read hZ.fst_nhds (ca.comp (ha.prodMk hZ.snd_nhds.fst_nhds))
  have h₂ := tendsto_read hZ.fst_nhds (cb.comp (ha.prodMk hZ.snd_nhds.snd_nhds))
  exact (h₁.mul (Complex.continuous_conj.continuousAt.tendsto.comp h₂)).mul
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hr)

end Admitted
end PMix.Lineage.Atlas
end
