module

public import LightMixing.LinearRoof
public import LightMixing.SpecialFlows

@[expose] public section

/-! ## LightMixing.ExamplesIntervalSteps -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory Set Filter Exchange LinearRoof Multiplicative
open scoped Topology

variable {X : Type*} [MeasurableSpace X]
    {R : Mixing.System (Multiplicative ℝ) X}

namespace StepFlow

variable {J : Type*} [Fintype J]

/-- Finite sums of constants times indicators of half-open intervals
in circle coordinates. No independence or rationality restriction is
imposed on the constants or the endpoints. -/
def intervalSteps (l u h : J → ℝ) (x : T) : ℝ :=
  ∑ i, h i * (if rep x ∈ Ico (l i) (u i) then 1 else 0 : ℝ)

theorem as_initial (l u h : J → ℝ) (hle : ∀ i, l i ≤ u i) :
    intervalSteps l u h = steps (Sum.elim u l) (Sum.elim h (-h)) := by
  funext x
  simp only [intervalSteps,steps,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Pi.neg_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hl : rep x < l i
  · simp [mem_Ico,hl.not_ge,hl,hl.trans_le (hle i)]
  · by_cases hu : rep x < u i
    · simp [mem_Ico,le_of_not_gt hl,hl,hu]
    · simp [mem_Ico,hl,hu]

theorem interval_step_flow [StandardBorelSpace X] {a : ℝ} {f : T → ℝ}
    (S : Suspension R volume (rot a) f) (ha : Irrational a)
    (l u h : J → ℝ) (hl : ∀ i, 0 ≤ l i) (hu : ∀ i, u i ≤ 1)
    (hle : ∀ i, l i ≤ u i) (hf : f =ᵐ[volume] intervalSteps l u h)
    {t : ℝ} (ht : t ≠ 0) :
    (timeMap R t).IsSupportGenerated (freeUltrafilters (Multiplicative ℤ)) ∧
      ∃ p ∈ freeUltrafilters (Multiplicative ℤ), FiniteTimeLimit R t p := by
  rw [as_initial l u h hle] at hf
  refine step_flow S ha _ _ ?_ hf ht
  rintro (i|i)
  · exact ⟨(hl i).trans (hle i),hu i⟩
  · exact ⟨hl i,(hle i).trans (hu i)⟩

end StepFlow
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesStepChange -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory Set Filter Exchange LinearRoof Multiplicative
open scoped Topology

variable {X : Type*} [MeasurableSpace X]
    {R : Mixing.System (Multiplicative ℝ) X}

namespace StepFlow

/-- The paper's finite convex limit property for invertible maps.
All maps in the combination act on the underlying probability space. -/
def AutomorphismLimit (S : Mixing.System (Multiplicative ℤ) X) : Prop :=
  ∃ (p : Ultrafilter (Multiplicative ℤ)) (k : ℕ) (w : Fin k → ℝ)
    (e : Fin k → (X ≃ᵐ X)) (he : ∀ i, MeasurePreserving (e i) S.measure S.measure),
    p ∈ freeUltrafilters (Multiplicative ℤ) ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
    ∀ v, ultrafilterOperator S.koopmanRep p v =
      ∑ i, w i • Lp.compMeasurePreserving (e i) (he i) v

theorem automorphism_limit {t : ℝ} {p : Ultrafilter (Multiplicative ℤ)}
    (hp : p ∈ freeUltrafilters (Multiplicative ℤ)) (h : FiniteTimeLimit R t p) :
    AutomorphismLimit (timeMap R t) := by
  obtain ⟨E,w,hw,hs,he,hl⟩ := h
  let d := (Fintype.equivFin E).symm
  refine ⟨p,_,fun i ↦ w (d i),fun i ↦ asEquiv R (-(d i).1),fun i ↦ he (d i),
    hp,fun i ↦ hw _,(d.sum_comp w).trans hs,fun v ↦ ?_⟩
  exact (hl v).trans (d.sum_comp (fun i ↦ w i •
    Lp.compMeasurePreserving (run R (-i.1)) (run_preserves R _) v)).symm

def speed (R : Mixing.System (Multiplicative ℝ) X) (c : ℝ) :
    Mixing.System (Multiplicative ℝ) X where
  measure := R.measure
  probability := R.probability
  act g := run R (g.toAdd*c)
  act_one := by funext x; simp [run_zero]
  act_mul g h := by funext x; simp [add_mul,run_add]
  preserves _ := run_preserves R _

theorem change_time (R : Mixing.System (Multiplicative ℝ) X) {c : ℝ} (hc : c ≠ 0)
    (t : ℝ) : timeMap (speed R c) (t/c) = timeMap R t := by
  unfold timeMap
  rw [Mixing.System.mk.injEq]
  refine ⟨rfl,?_⟩
  funext g
  change run R ((g.toAdd * (t/c)) * c) = run R (g.toAdd * t)
  rw [mul_assoc,div_mul_cancel₀ _ hc]

end StepFlow
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesVerticalFlows -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory Set Filter Exchange LinearRoof Multiplicative
open scoped Topology

variable {X : Type*} [MeasurableSpace X]
    {R : Mixing.System (Multiplicative ℝ) X}

namespace StepFlow

/-- A vertical flow expressed in suspension coordinates, up to a
nonzero constant time change. The roof may be changed on a null set. -/
def StepRepresentation (R : Mixing.System (Multiplicative ℝ) X) : Prop :=
  ∃ (c a : ℝ) (k : ℕ) (b h : Fin k → ℝ) (f : T → ℝ),
    c ≠ 0 ∧ Irrational a ∧ (∀ i, b i ∈ Icc (0:ℝ) 1) ∧
    f =ᵐ[volume] steps b h ∧ Nonempty (Suspension (speed R c) volume (rot a) f)

def AllTimeMaps (R : Mixing.System (Multiplicative ℝ) X) : Prop :=
  ∀ t : ℝ, t ≠ 0 →
    IsMildlyMixing (timeMap R t).koopmanZeroRep ∧
    (timeMap R t).IsSupportGenerated (freeUltrafilters (Multiplicative ℤ)) ∧
    AutomorphismLimit (timeMap R t)

/-- The interval-step corollary on the explicit normalized half-open
suspension. Each real coefficient is arbitrary. The roof itself is
measurable and bounded above and away from zero. -/
theorem interval_roof {J : Type*} [Fintype J] (F : Roof T) {a : ℝ}
    (ha : Irrational a) (l u h : J → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hu : ∀ i, u i ≤ 1) (hle : ∀ i, l i ≤ u i)
    (hf : F.f =ᵐ[volume] intervalSteps l u h) {t : ℝ} (ht : t ≠ 0) :
    (timeMap (F.action (a:T)) t).IsSupportGenerated (freeUltrafilters (Multiplicative ℤ)) ∧
    AutomorphismLimit (timeMap (F.action (a:T)) t) := by
  have hs : Suspension (F.action (a:T)) volume (rot a) F.f := F.suspension _
  obtain ⟨hg,p,hp,h⟩ := interval_step_flow hs ha l u h hl hu hle hf ht
  exact ⟨hg,automorphism_limit hp h⟩

theorem scaled_step_flow [StandardBorelSpace X] {J : Type*} [Fintype J]
    {c a : ℝ} {f : T → ℝ} (hc : c ≠ 0)
    (S : Suspension (speed R c) volume (rot a) f) (ha : Irrational a)
    (b h : J → ℝ) (hb : ∀ i, b i ∈ Icc (0:ℝ) 1) (hf : f =ᵐ[volume] steps b h)
    (hm : MildFlow R) : AllTimeMaps R := by
  intro t ht
  obtain ⟨hg,p,hp,hf'⟩ := step_flow S ha b h hb hf (div_ne_zero ht hc)
  have hlim := automorphism_limit hp hf'
  rw [change_time R hc] at hg hlim
  exact ⟨hm.time_map ht,hg,hlim⟩

theorem represented [StandardBorelSpace X] (hm : MildFlow R)
    (hs : StepRepresentation R) : AllTimeMaps R := by
  obtain ⟨c,a,_,b,h,f,hc,ha,hb,hf,⟨S⟩⟩ := hs
  exact scaled_step_flow hc S ha b h hb hf hm

/-- Deduction for a parameter space of vertical flows on possibly
different underlying spaces. The density of mildly mixing vertical
flows represented as rescaled step suspensions is the external input. -/
theorem dense_vertical {B : Type*} [TopologicalSpace B] {Y : B → Type*}
    [∀ b, MeasurableSpace (Y b)] [∀ b, StandardBorelSpace (Y b)]
    (V : ∀ b, Mixing.System (Multiplicative ℝ) (Y b))
    (h : Dense {b | MildFlow (V b) ∧ StepRepresentation (V b)}) :
    Dense {b | AllTimeMaps (V b)} := by
  refine Dense.mono ?_ h
  rintro b ⟨hm,hs⟩
  exact represented hm hs

end StepFlow
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesCitedFlows -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory Set Filter Exchange LinearRoof
open scoped Topology


/-- The sole dynamical input from Frączek's mild mixing theorem is
the absence of rigid vectors along escaping real times. The other
conclusions here come from the step-roof computation. -/
theorem Golden.time_maps (hm : MildFlow Golden.special) {t : ℝ} (ht : t ≠ 0) :
    IsMildlyMixing (timeMap Golden.special t).koopmanZeroRep ∧
    (timeMap Golden.special t).IsSupportGenerated (freeUltrafilters (Multiplicative ℤ)) ∧
    ∃ p ∈ freeUltrafilters (Multiplicative ℤ), FiniteTimeLimit Golden.special t p :=
  ⟨hm.time_map ht,Golden.support_and_finite ht⟩

namespace DoubleRoof

local instance : Measure.IsAddRightInvariant (volume : Measure (T × T)) :=
  inferInstanceAs (Measure.IsAddRightInvariant ((volume : Measure T).prod volume))

/-- The two-dimensional roof, using simultaneous denominators with
the elementary convergent error bound. No bounded-type assumption
is needed once mild mixing and lack of partial rigidity of the flow
are supplied as the two cited external inputs. -/
theorem time_maps {a b : ℝ} (h : Independent a b)
    (r : ℕ → Approx a) (s : ℕ → Approx b)
    (hr : Tendsto (fun j ↦ (r j).q) atTop atTop) (hs : ∀ j, (r j).q = (s j).q)
    (hm : MildFlow (special a b))
    (hn : ∀ c : ℝ, 0 < c → ¬ PartiallyRigidFlow (special a b) c)
    {t : ℝ} (ht : t ≠ 0) :
    IsMildlyMixing (timeMap (special a b) t).koopmanZeroRep ∧
    (timeMap (special a b) t).IsSupportGenerated (freeUltrafilters (Multiplicative ℤ)) ∧
    ¬ PR (timeMap (special a b) t) := by
  refine ⟨hm.time_map ht,?_,?_⟩
  · exact full2 (ceiling.suspension ((a:T),(b:T))) h.irrational
      (ergodic_translation h r s hr hs) r s hr hs ht
  · rintro ⟨c,hc,hp⟩
    exact hn c hc (real_partial_of_time_map ht hp)

def keane (E : Keane.Expansion) := special (E.x 0) (Int.fract (1 / E.x 0))

theorem keane_time_maps (E : Keane.Expansion) (hm : MildFlow (keane E))
    (hn : ∀ c : ℝ, 0 < c → ¬ PartiallyRigidFlow (keane E) c)
    {t : ℝ} (ht : t ≠ 0) :
    IsMildlyMixing (timeMap (keane E) t).koopmanZeroRep ∧
    (timeMap (keane E) t).IsSupportGenerated (freeUltrafilters (Multiplicative ℤ)) ∧
    ¬ PR (timeMap (keane E) t) := by
  refine ⟨hm.time_map ht,support E ht,?_⟩
  rintro ⟨c,hc,hp⟩
  exact hn c hc (real_partial_of_time_map ht hp)

end DoubleRoof

end LightMixing.Flow
end
end
