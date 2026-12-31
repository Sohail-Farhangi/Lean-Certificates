module

public import PMix.MaskSignal

/-! # Joint convergence of phases and weighted tower observations -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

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
    ∀ᵐ p ∂(J : Measure Graph), ∀ z : Book (n+2), Tuned z →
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
end PMix.Reversal.Atlas
