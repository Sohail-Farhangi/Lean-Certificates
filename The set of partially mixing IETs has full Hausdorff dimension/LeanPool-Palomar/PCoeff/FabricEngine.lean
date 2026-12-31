module

public import PCoeff.FabricTwists
public import PMix.TwistAlone
public import PMix.TwistSmall
public import PMix.TwistTime
public import PMix.TwistForward

/-! # Averaging the rational action for compatible phases -/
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

open ProbabilityTheory
open scoped ProbabilityTheory
variable {π : Measure (Book (n+1))}


abbrev Air := Book (n+1) × C.Pair

def ride (q : ℚ) : C.Air → C.Air :=
  Prod.map id (C.V.together.move q)

def engine (q : ℚ) (p : C.Air) :=
  if C.Sings p.1 then C.beat p.1 q p.2 else 1

theorem ride_meas (q : ℚ) : Measurable (C.ride q) :=
  measurable_id.prodMap (C.both_meas _)

theorem engine_one (q : ℚ) : IsPhase (C.engine q) := by
  constructor
  · have hm : Measurable (fun p : C.Air ↦ C.voice p.1 q p.2.1) :=
      mread measurable_fst ((C.mtally _).comp measurable_snd.fst)
    have hn : Measurable (fun p : C.Air ↦ C.voice p.1 q p.2.2) :=
      mread measurable_fst ((C.mtally _).comp measurable_snd.snd)
    exact Measurable.ite (C.sings_closed.measurableSet.preimage measurable_fst)
      (hm.mul (Complex.continuous_conj.measurable.comp hn)) measurable_const
  intro p
  unfold engine
  split
  · rename_i h; exact (C.beat_one h.toTuned _).2 _
  exact norm_one

def Alone (ν : Measure C.Pair) (π : Measure (Book (n+1))) :=
  ∀ f : C.Air → ℂ, Measurable f → Hull.Fixed (π.prod ν) C.ride C.engine f →
    ∀ᵐ p ∂π.prod ν, p.2.1 ≠ p.2.2 → f p = 0

theorem alone_reject [IsFiniteMeasure ν] [IsFiniteMeasure π]
    (ht : ∀ᵐ z ∂π, C.Sings z) (h : C.Rejects ν π) : C.Alone ν π := by
  intro f hf hi
  suffices h₀ : ∀ᵐ p ∂π.prod ν, f p = 0 from h₀.mono fun _ hp _ ↦ hp
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf measurable_const)).mpr ?_
  have ha := ae_all_iff.mpr fun q : ℚ ↦ Measure.ae_ae_of_ae_prod (hi q)
  filter_upwards [ha,h,ht] with z hz hh hu
  apply hh (fun p ↦ f (z,p)) (hf.comp measurable_prodMk_left)
  intro q
  filter_upwards [hz q] with p hp
  change C.engine q (z,p) * f (C.ride q (z,p)) = f (z,p) at hp
  rw [engine,ite_eq_left hu] at hp
  exact hp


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

open ProbabilityTheory
open scoped ProbabilityTheory
variable {π : Measure (Book (n+1))}


open Hull

variable {f u : C.Air → ℂ}

theorem blend_diag (h : Blend C.ride C.engine u f)
    (hu : ∀ p : C.Air, p.2.1 = p.2.2 → u p = 0) (p : C.Air) (hp : p.2.1 = p.2.2) :
    f p = 0 := by
  induction h generalizing p with
  | seed => exact hu _ hp
  | pull _ q ih =>
    rw [act,ih _ (congrArg (C.V.move q) hp),mul_zero]
  | half _ _ ih ig => simp only [ih p hp,ig p hp,zero_add,zero_div]

theorem alone_small [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    (h : C.Alone ν π)
    (a : Hull.Admissible (π.prod ν) C.ride C.engine u)
    (hu : ∀ p : C.Air, p.2.1 = p.2.2 → u p = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ f, Blend C.ride C.engine u f ∧ (∫ p, ‖f p‖ ∂π.prod ν) < ε := by
  obtain ⟨F,hF,hm,ht,hi⟩ := projection a
  have hc : ∀ᵐ p ∂π.prod ν, Tendsto (fun n ↦ ‖F n p‖) atTop (𝓝 0) := by
    filter_upwards [ht,h (point F) hm hi] with p hp hz
    by_cases ho : p.2.1 = p.2.2
    · apply tendsto_const_nhds.congr'
      exact .of_forall fun j ↦ by simp only [C.blend_diag (hF j) hu p ho,norm_zero]
    simpa only [hz ho,norm_zero] using hp.norm
  have hl := tendsto_integral_of_dominated_convergence (F:=fun n p ↦ ‖F n p‖)
    (f:=fun _ ↦ (0:ℝ)) (fun _ ↦ (1:ℝ)) (fun n ↦ (hF n).integrable a |>.norm.aestronglyMeasurable)
    (integrable_const _) (fun n ↦ .of_forall fun p ↦ by
      rw [norm_norm]; exact (hF n).bounds a p) hc
  rw [integral_zero] at hl
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds he)).exists
  exact ⟨F n,hF n,hn⟩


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

open ProbabilityTheory
open scoped ProbabilityTheory
variable {π : Measure (Book (n+1))}


open PMix.Twist.Hull

theorem engine_zero (p : C.Air) : C.engine 0 p = 1 := by
  by_cases hz : C.Sings p.1
  · simp [engine,hz,beat,pairPhase,(C.voiced hz).zero]
  simp [engine,hz]

theorem engine_add (p : C.Air) (q t : ℚ) :
    C.engine (q+t) p = C.engine q p * C.engine t (C.ride q p) := by
  have he : (C.ride q p).1 = p.1 := rfl
  unfold engine
  rw [he]
  by_cases hz : C.Sings p.1
  · simp only [ite_eq_left hz,beat,pairPhase,Rat.cast_add,(C.voiced hz).add,map_mul]
    simp only [ride,Prod.map,Motion.together,Equiv.prodCongr_apply]
    ring
  rw [ite_eq_right hz,ite_eq_right hz,ite_eq_right hz,one_mul]

def planMean (u : C.Air → ℂ) (v : Plan) (p : C.Air) :=
  v.eval (fun q ↦ act C.ride C.engine q u p)

theorem planMean_delay (u : C.Air → ℂ) (v : Plan) (q : ℚ) :
    C.planMean u (v.delay q) = act C.ride C.engine q (C.planMean u v) := by
  funext p
  apply Plan.scaled
  intro t
  have he : C.ride (q+t) p = C.ride t (C.ride q p) :=
    Prod.ext rfl (by simp only [ride,Prod.map,Rat.cast_add,C.V.together.add])
  rw [act,act,C.engine_add,he,mul_assoc]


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

open ProbabilityTheory
open scoped ProbabilityTheory
variable {π : Measure (Book (n+1))}


open PMix.Twist.Hull

variable {f u : C.Air → ℂ}

theorem blend_plan (h : Blend C.ride C.engine u f) : ∃ v : Plan, C.planMean u v = f := by
  induction h with
  | seed =>
    refine ⟨.time 0,?_⟩
    funext p
    change C.engine 0 p * u (C.ride 0 p) = _
    rw [C.engine_zero,one_mul]
    exact congrArg u (Prod.ext rfl (by simp only [ride,Prod.map,Rat.cast_zero,C.V.together.zero]))
  | pull _ q ih =>
    obtain ⟨v,rfl⟩ := ih
    exact ⟨v.delay q,C.planMean_delay _ _ _⟩
  | half _ _ ih ig =>
    obtain ⟨v,rfl⟩ := ih
    obtain ⟨w,rfl⟩ := ig
    exact ⟨.half v w,rfl⟩

theorem small_forward [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    (h : C.Alone ν π)
    (a : Hull.Admissible (π.prod ν) C.ride C.engine u)
    (hu : ∀ p : C.Air, p.2.1 = p.2.2 → u p = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ v : Plan, v.Forward ∧ (∫ p, ‖C.planMean u v p‖ ∂π.prod ν) < ε := by
  obtain ⟨f,hf,hl⟩ := C.alone_small h a hu he
  obtain ⟨v,hv⟩ := C.blend_plan hf
  obtain ⟨q,hq⟩ := v.schedule
  refine ⟨v.delay q,hq q le_rfl,?_⟩
  rw [C.planMean_delay,hv]
  simp only [act,norm_mul,(a.phase q).2,one_mul]
  rw [← integral_map (a.mp q).measurable.aemeasurable
    (hf.meas a).norm.aestronglyMeasurable,(a.mp q).map_eq]
  exact hl


end PMix.Fixed.Fabric.Sheet
end
