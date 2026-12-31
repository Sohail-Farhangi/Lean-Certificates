module

public import PCoeff.FabricSong
public import PCoeff.FabricSnapshots
public import PMix.TwistTests
public import PMix.TwistRational
public import PMix.TwistBeat
public import PMix.TwistFar
public import PMix.TwistReject

/-! # Rational-time phase tests and separation of transfer functions -/
@[expose] public section
noncomputable section

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {n : ℕ} (C : Sheet (n+1)) {ν : Measure C.Pair}

open PMix.Twist PMix.Variation PMix.Zip Period
open scoped Classical Matrix
variable {z w : Book (n+1)} {p : C.Points} {s t : ℝ}

open PMix.Components


theorem good_of_rat [IsFiniteMeasure ν] (hz : Tuned z) {d : ℝ}
    (h : ∀ q : ℚ, diff ν (C.voice z q) ≤ d) : Good ν (C.voice z) d := by
  intro t
  obtain ⟨q,hq,ht⟩ := rats_above t
  have hu : Tendsto (fun j ↦ (q j : ℝ)) atTop (𝓝[≥] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,.of_forall fun j ↦ (hq j).le⟩
  let f (t : ℝ) (p : C.Pair) := ‖C.voice z t p.1 - C.voice z t p.2‖
  have hm r : Measurable (f r) :=
    (((C.mvoice z r).comp measurable_fst).sub ((C.mvoice z r).comp measurable_snd)).norm
  have hb r (p : C.Pair) : ‖f r p‖ ≤ 2 := by
    unfold f voice
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (by rw [hz.unit,hz.unit]; norm_num)
  have he (p : C.Pair) : Tendsto (fun j ↦ f (q j) p) atTop (𝓝 (f t p)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hu.eventually (C.voice_near t p.1),hu.eventually (C.voice_near t p.2)]
      with j hj hk
    simp only [f,voice,hj,hk]
  have hl := tendsto_integral_of_dominated_convergence (μ:=ν)
    (F:=fun j ↦ f (q j)) (f:=f t) (fun _ ↦ (2:ℝ))
    (fun _ ↦ (hm _).aestronglyMeasurable) (integrable_const _)
    (fun _ ↦ .of_forall (hb _)) (.of_forall he)
  exact le_of_tendsto hl (.of_forall fun j ↦ h (q j))


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {n : ℕ} (C : Sheet (n+1)) {ν : Measure C.Pair}

open PMix.Twist PMix.Variation PMix.Zip Period
open scoped Classical Matrix
variable {z w : Book (n+1)} {p : C.Points} {s t : ℝ}

open PMix.Components


theorem rat_erg [IsProbabilityMeasure ν] (hm : ∀ t, MeasurePreserving (C.V.together.move t) ν ν)
    (he : ErgodicLaw (Twist.action C.V.together) ν) :
    ErgodicLaw (fun q : ℚ ↦ Twist.action C.V.together (q:ℝ)) ν := by
  apply extreme (fun q : ℚ ↦ hm q)
  intro s _ ht
  have h := C.pair_of_rat ht
  ext E hE
  have hd := limit_mass h hE (ae_restrict_of_ae (he.density hm hE))
  rw [measureReal_restrict_apply_univ] at hd
  rw [Measure.smul_apply,smul_eq_mul]
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) |>.mp
  rw [ENNReal.toReal_mul]
  exact hd


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {n : ℕ} (C : Sheet (n+1)) {ν : Measure C.Pair}

open PMix.Twist PMix.Variation PMix.Zip Period
open scoped Classical Matrix
variable {z w : Book (n+1)} {p : C.Points} {s t : ℝ}

open PMix.Components


open scoped ComplexConjugate

theorem voice_unit (hz : Tuned z) (t : ℝ) : IsPhase (C.voice z t) :=
  ⟨C.mvoice _ _,fun _ ↦ hz.unit _⟩

theorem sings_closed : IsClosed {z : Book (n+1) | C.Sings z} := by
  have he : {z : Book (n+1) | C.Sings z} =
      {z | Tuned z} ∩ ⋂ a, ⋂ b, ⋂ (_ : coord C.r a = coord C.r b), {z | z a = z b} := by
    ext z
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter]
    exact ⟨fun h ↦ ⟨h.toTuned,h.respects⟩,fun h ↦ ⟨h.1,h.2⟩⟩
  rw [he]
  exact tuned_closed.inter (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
    isClosed_iInter fun _ ↦ isClosed_eq (continuous_apply a) (continuous_apply b))

def beat (z : Book (n+1)) (t : ℝ) := pairPhase (C.voice z t)

theorem beat_one (hz : Tuned z) (t : ℝ) : IsPhase (C.beat z t) :=
  (C.voice_unit hz t).pair

theorem beat_gap (hz : Tuned z) (hw : Tuned w) (t : ℝ) :
    diff ν (C.voice (quotient z w) t) =
      ∫ p, ‖C.beat z t p - C.beat w t p‖ ∂ν := by
  apply integral_congr_ae
  refine .of_forall fun p ↦ ?_
  have h : pairPhase (C.voice (quotient z w) t) p =
      C.beat z t p * conj (C.beat w t p) := by
    simp only [beat,pairPhase,voice,quotient,map_mul]
    ring
  dsimp only
  rw [← phase_ratio ((C.voice_unit (hz.quotient hw) t).2 p.2),
    ← phase_ratio ((C.beat_one hw t).2 p)]
  exact congrArg (fun z : ℂ ↦ ‖z-1‖) h


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {n : ℕ} (C : Sheet (n+1)) {ν : Measure C.Pair}

open PMix.Twist PMix.Variation PMix.Zip Period
open scoped Classical Matrix
variable {z w : Book (n+1)} {p : C.Points} {s t : ℝ}

open PMix.Components


def Transfers (ν : Measure C.Pair) (z : Book (n+1)) (f : C.Pair → ℂ) :=
  Hull.Fixed ν (fun q : ℚ ↦ Twist.action C.V.together q) (fun q ↦ C.beat z q) f

theorem transfers_far [IsFiniteMeasure ν] (hm : ∀ t, MeasurePreserving (C.V.together.move t) ν ν)
    {f g : C.Pair → ℂ} {d : ℝ} (hz : Tuned z) (hw : Tuned w)
    (hf : IsPhase f) (hg : IsPhase g) (hi : C.Transfers ν z f) (hj : C.Transfers ν w g)
    (hn : ¬ Good ν (C.voice (quotient z w)) d) :
    d/2 ≤ dist ((hf.int (m:=ν)).toL1 f) ((hg.int (m:=ν)).toL1 g) := by
  rw [phase_dist hf hg]
  by_contra! h
  apply hn
  apply C.good_of_rat (hz.quotient hw)
  intro q
  rw [C.beat_gap hz hw]
  exact (twist_gap (hm q) (C.beat_one hz _) (C.beat_one hw _) hf hg (hi q) (hj q)).trans
    (by linarith)


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {n : ℕ} (C : Sheet (n+1)) {ν : Measure C.Pair}

open PMix.Twist PMix.Variation PMix.Zip Period
open scoped Classical Matrix
variable {z w : Book (n+1)} {p : C.Points} {s t : ℝ}

open PMix.Components


def Rejects (ν : Measure C.Pair) (π : Measure (Book (n+1))) :=
  ∀ᵐ z ∂π, ∀ f : C.Pair → ℂ, Measurable f → C.Transfers ν z f → ∀ᵐ p ∂ν, f p = 0

theorem rejects_of_gap [IsProbabilityMeasure ν] (hm : ∀ t, MeasurePreserving (C.V.together.move t) ν ν)
    (he : ErgodicLaw (Twist.action C.V.together) ν)
    {π : Measure (Book (n+1))} (hz : ∀ᵐ z ∂π, Tuned z) {d : ℝ} (hd : 0 < d)
    (h : ∀ᵐ z ∂π, ∀ᵐ w ∂π, ¬ Good ν (C.voice (quotient z w)) d) :
    C.Rejects ν π := by
  have := C.std
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  have : SecondCountableTopology (Lp ℂ 1 ν) := inferInstance
  let E (z : Book (n+1)) (u : Lp ℂ 1 ν) :=
    ∃ (f : C.Pair → ℂ) (hf : IsPhase f), C.Transfers ν z f ∧ (hf.int (m:=ν)).toL1 f = u
  have hs : ∀ᵐ z ∂π, ∀ u, ¬ E z u := by
    apply sparse_fibres E (half_pos hd)
    filter_upwards [h,hz] with z hh h₁
    filter_upwards [hh,hz] with w hn h₂
    rintro _ _ ⟨f,hf,hi,rfl⟩ ⟨g,hg,hj,rfl⟩
    exact C.transfers_far hm h₁ h₂ hf hg hi hj hn
  filter_upwards [hs,hz] with z h₀ ht
  intro f hf hi
  by_contra hn
  obtain ⟨g,hg,hg'⟩ := Hull.unit_fixed (C.rat_erg hm he)
    (fun q : ℚ ↦ hm q) (fun q ↦ C.beat_one ht q) hf hi hn
  exact h₀ _ ⟨g,hg,hg',rfl⟩


end PMix.Fixed.Fabric.Sheet
end
