module

public import PMix.HullUnit
public import PMix.HullReal

/-! # Unit-valued cocycles and their affine orbit of the constant one -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


open Hull
variable {A : ℝ → X → ℂ} {f : X → ℂ}

structure Cocycle (T : Motion X) (A : ℝ → X → ℂ) : Prop where
  unit : ∀ t, IsPhase (A t)
  zero : ∀ x, A 0 x = 1
  add : ∀ s t x, A (s+t) x = A s x * A t (T.move s x)

abbrev action (T : Motion X) := fun t ↦ ⇑(T.move t)

theorem Cocycle.pow (h : Cocycle T A) (k : ℕ) : Cocycle T (fun t x ↦ A t x ^ k) where
  unit t := (h.unit t).pow k
  zero x := by rw [h.zero,one_pow]
  add s t x := by rw [h.add,mul_pow]

theorem Cocycle.admissible (h : Cocycle T A)
    (hm : ∀ t, MeasurePreserving (T.move t) m m) :
    Admissible m (action T) A (fun _ ↦ (1:ℂ)) :=
  ⟨hm,h.unit,measurable_const,fun _ ↦ le_of_eq norm_one⟩

theorem Cocycle.combine (h : Cocycle T A) (s t : ℝ) (f : X → ℂ) :
    act (action T) A s (act (action T) A t f) = act (action T) A (s+t) f := by
  funext x
  simp only [act,action,h.add,T.add,mul_assoc]

theorem Cocycle.positive [IsProbabilityMeasure m] (h : Cocycle T A)
    (hm : ∀ t, MeasurePreserving (T.move t) m m)
    (hp : ∀ t, meanError m (A t) < 1/2)
    (hf : Blend (action T) A (fun _ ↦ (1:ℂ)) f) :
    ∀ t, 1/2 ≤ realMean m (act (action T) A t f) := by
  induction hf with
  | seed =>
    intro t
    have he : act (action T) A t (fun _ ↦ 1) = A t := funext fun x ↦ mul_one _
    rw [he]
    exact mean_pos (h.unit t) (hp t)
  | pull _ i ih =>
    intro t
    rw [h.combine]
    exact ih _
  | @half f g hf hg ih ig =>
    intro t
    have he : act (action T) A t (fun x ↦ (f x + g x)/2) =
        fun x ↦ (act (action T) A t f x + act (action T) A t g x)/2 := by
      funext x
      rw [act,act,act,← mul_div_assoc,mul_add]
    rw [he,mean_half ((hf.pull t).integrable (h.admissible hm))
      ((hg.pull t).integrable (h.admissible hm))]
    linarith only [ih t,ig t]

end PMix.Twist
