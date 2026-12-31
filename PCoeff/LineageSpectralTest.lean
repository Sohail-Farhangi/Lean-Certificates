module

public import PCoeff.LineageMeans
public import PMix.StripOld
public import PMix.StripSpectral
public import PMix.StripTest
public import PMix.StripClean

/-! # The grouped spectral test and its continuity sets -/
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

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}


variable {m a s : ℕ} {R : Finset ℕ} {d : ℤ} {E : Set ℝ} {q : Plane}


variable {B : Set ℝ} {M : Fin (n+2)} {a' : ℕ}

def gapTest (E B B' : Set ℝ) (p : Plane) :=
  flag E p.1 * (flag B p.2 - flag B' p.2)

def checkOld (U : Atlas n) (ω : ℕ → Fin U.m) (m : ℕ)
    (E B B' : Set ℝ) (p : Plane) :=
  gapTest E B B' (p.1,climb U.docket (U.parameter ω) m p.1)

variable {A}

theorem Seated.check (h : A.Seated j m I K r d p)
    (he : (A.chain.level j).Names (flag E)) (hs : s ≤ j) (ha : a+1 < A.chain.clock s M) :
    checkOld U ω m E ((U.stage ω s).floorSet M a) ((U.stage ω s).floorSet M (a+1)) p =
    A.chain.trial E s M a j I K d r := by
  have h₁ := A.chain.later_names hs (A.chain.start_name (Nat.lt_of_succ_lt ha))
  have h₂ := A.chain.later_names hs (A.chain.start_name ha)
  rw [Chain.trial,Chain.contrast,A.chain.bit_eq he h.src h.left,
    A.chain.bit_eq h₁ h.dst h.right,A.chain.bit_eq h₂ h.dst h.right]
  rfl

theorem UniformStrip.mean_old (h : A.UniformStrip j m I K R f)
    (he : (A.chain.level j).Names (flag E)) (hs : s ≤ j) (ha : a+1 < A.chain.clock s M) :
    (∫ p, readWeight U ω j m f p *
      (∑ r ∈ R, A.chain.trial E s M a j I K ⌊oldGap U ω j m p⌋ r) ∂μ.prod μ) =
       (R.card:ℝ) * ∫ p, readWeight U ω j m f p *
        checkOld U ω m E ((U.stage ω s).floorSet M a) ((U.stage ω s).floorSet M (a+1)) p
          ∂μ.prod μ :=
  h.average (fun r d ↦ A.chain.trial E s M a j I K d r)
    (fun _ _ ↦ A.chain.trial_bound _ _ _ _ _ _ _ _ _) _
    (fun _ _ _ _ _ hc ↦ hc.check he hs ha)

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

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}


variable {m a s : ℕ} {R : Finset ℕ} {d : ℤ} {E : Set ℝ} {q : Plane}

namespace UniformStrip
variable {A} (h : A.UniformStrip j m I K R f)


variable {M : Fin (n+2)}

include h

theorem spectral (he : (A.chain.level j).Names (flag E))
    (hs : s ≤ j) (ha : a+1 < A.chain.clock s M) :
    ((U.stage ω (j+1)).width 0 * (R.card:ℝ) *
      (∫ p, readWeight U ω j m f p *
        checkOld U ω m E ((U.stage ω s).floorSet M a) ((U.stage ω s).floorSet M (a+1)) p
          ∂μ.prod μ))^2 ≤ energy U ω j m f ((U.stage ω s).floorSet M (a+1)) := by
  obtain ⟨c,hc⟩ := A.chain.copy_at j I 0
  obtain ⟨w,hw⟩ := A.chain.copy_at j K 0
  let W := (U.stage ω (j+1)).width 0
  let G := fun p ↦ W * ∑ r ∈ R, A.chain.trial E s M a j I K ⌊oldGap U ω j m p⌋ r
  let v := event (A.chain.plate E j I (j+1) 0 c R)
  have hv : ‖v‖ ≤ 1 := A.chain.plate_norm hc h.inside E
  have hh : ∀ p ∈ squareUnit, ∀ d : ℤ, oldGap U ω j m p = d →
      readWeight U ω j m f p ≠ 0 →
      (G p : ℂ) = matrixEntry (pullRep U ω) v (event ((U.stage ω s).floorSet M (a+1)))
        ((w:ℤ)-c+d) := by
    intro p hp d hd hn
    obtain ⟨r,_,e,hh,hf⟩ := h.support p hp hn
    have heq : d = e := Int.cast_injective (α := ℝ) (hd.symm.trans (hh.diff hp))
    subst e
    unfold G
    rw [hd,Int.floor_intCast]
    exact (A.chain.entry_plate hc hw ha hs E h.inside hf).symm
  have hz := A.old_bound j m h.bounded _ v hv ((w:ℤ)-c) G hh
  rw [mul_assoc,← h.mean_old he hs ha]
  refine le_trans (le_of_eq ?_) hz
  congr 1
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun p ↦ mul_left_comm _ _ _)

end UniformStrip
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

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}

variable {L : ProbabilityMeasure Picture}
    {π : A.chain.Channel → ProbabilityMeasure (Book (n+2))}

set_option synthInstance.maxSize 4096

open PMix.Lineage.Strip
variable {M : Fin (n+2)} {s a s' a' : ℕ} {α β : ℝ} {E B B' : Set ℝ}


theorem old_marginals (v : A.SpectralView A.chain.channels u L b k π) :
    FixedMarginals (L.map Prod.snd) := by
  let T := exchange U.docket.π (U.docket.strip (U.parameter ω))
  have hh : GraphLimit T (L.map Prod.snd) := by
    have he := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ v.law continuous_snd
    simp only [A.record_old] at he
    exact ⟨k,v.late,he⟩
  exact hh.marginals (exchange_preserves U.docket.π (U.docket.norm (U.normalized ω)))

theorem old_tests {g : Plane → ℝ} (v : A.SpectralView A.chain.channels u L b k π)
    (h : Masks (L.map Prod.fst) b F f)
    (hm : Measurable g) (hg : ∀ p, |g p| ≤ 1)
    (hc : ∀ᵐ y ∂(L.map Prod.snd : Measure Plane), ContinuousAt g y) :
    Tendsto (fun j ↦ ∫ z, F (b j) z.1 * g z.2 ∂(recordLaw U ω (b j) (k j) : Measure Picture))
      atTop (𝓝 (∫ z, f z.1 * g z.2 ∂(L : Measure Picture))) := by
  have hh (f : Graph → ℝ) (h : Mask f) (z : Picture) : |f z.1 * g z.2| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg _)).trans (h.bound _)
  refine Weak.integral (f := fun j (z : Picture) ↦ F (b j) z.1 * g z.2)
    (g := fun z ↦ f z.1 * g z.2) v.law
    (fun j ↦ ((h.now _).meas.comp measurable_fst).mul (hm.comp measurable_snd))
    ((h.thenMask.meas.comp measurable_fst).mul (hm.comp measurable_snd))
    (fun _ ↦ .of_forall (hh _ (h.now _))) (.of_forall (hh _ h.thenMask)) ?_
  have hf : MeasurePreserving Prod.fst (L : Measure Picture) (L.map Prod.fst : Measure Graph) :=
    ⟨measurable_fst,rfl⟩
  have hs : MeasurePreserving Prod.snd (L : Measure Picture) (L.map Prod.snd : Measure Plane) :=
    ⟨measurable_snd,rfl⟩
  filter_upwards [hf.quasiMeasurePreserving.ae h.approach,hs.quasiMeasurePreserving.ae hc]
    with z hz hs'
  apply Weak.by_seq
  intro a ha w hw
  exact (hz.comp (ha.prodMk hw.fst_nhds)).mul (hs'.tendsto.comp hw.snd_nhds)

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

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}

variable {L : ProbabilityMeasure Picture}
    {π : A.chain.Channel → ProbabilityMeasure (Book (n+2))}

set_option synthInstance.maxSize 4096

open PMix.Lineage.Strip
variable {M : Fin (n+2)} {s a s' a' : ℕ} {α β : ℝ} {E B B' : Set ℝ}


theorem clean_floor (ha : a < A.chain.clock s M) :
    ∀ᵐ x ∂μ, ContinuousAt (flag ((U.stage ω s).floorSet M a)) x := by
  let V := U.stage ω s
  obtain ⟨l,hl⟩ := V.path.level_interval U.docket.valid V.cut ha
  change (U.stage ω s).floorSet M a = Ico l (l + V.width M) at hl
  rw [hl]
  have : NullSingletonClass μ := by unfold μ; infer_instance
  filter_upwards [μ.ae_ne l,μ.ae_ne (l+V.width M)] with x hx hy
  unfold ContinuousAt
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [fixed_Ico tendsto_const_nhds tendsto_const_nhds
    (show Tendsto id (𝓝 x) (𝓝 x) from tendsto_id) hx hy] with z hz
  change z ∈ Ico l (l+V.width M) ↔ _ at hz
  simp only [flag,indicator,hz]

theorem gap_bound (E B B' : Set ℝ) (p : Plane) : |gapTest E B B' p| ≤ 1 := by
  unfold gapTest flag indicator
  split_ifs <;> norm_num

theorem mgapTest (he : MeasurableSet E) (hb : MeasurableSet B) (hb' : MeasurableSet B') :
    Measurable (gapTest E B B') :=
  ((measurable_const.indicator he).comp measurable_fst).mul
    (((measurable_const.indicator hb).comp measurable_snd).sub
    ((measurable_const.indicator hb').comp measurable_snd))

theorem gap_clean {N : ProbabilityMeasure Plane} (h : FixedMarginals N)
    (he : ∀ᵐ x ∂μ, ContinuousAt (flag E) x)
    (hb : ∀ᵐ x ∂μ, ContinuousAt (flag B) x)
    (hb' : ∀ᵐ x ∂μ, ContinuousAt (flag B') x) :
    ∀ᵐ p ∂(N : Measure Plane), ContinuousAt (gapTest E B B') p := by
  have hf : MeasurePreserving Prod.fst (N : Measure Plane) μ :=
    ⟨measurable_fst,congrArg ProbabilityMeasure.toMeasure h.1⟩
  have hs : MeasurePreserving Prod.snd (N : Measure Plane) μ :=
    ⟨measurable_snd,congrArg ProbabilityMeasure.toMeasure h.2⟩
  filter_upwards [hf.quasiMeasurePreserving.ae he,hs.quasiMeasurePreserving.ae hb,
    hs.quasiMeasurePreserving.ae hb'] with p hp h₁ h₂
  exact (hp.comp continuousAt_fst).mul ((h₁.comp continuousAt_snd).sub (h₂.comp continuousAt_snd))

end Admitted
end PMix.Lineage.Atlas
end
