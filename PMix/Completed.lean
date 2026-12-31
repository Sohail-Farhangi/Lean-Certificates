module

public import PMix.Geometry
public import PMix.Statement
public import PMix.Consequences

/-!
# Borel tests and Lebesgue tests

The interval has measure μ = Lebesgue measure restricted to [0,1).
NullMeasurableSet means measurable for the completion of this measure.
Changing either test by a null set leaves the entire correlation sequence
unchanged, not just one limiting value.
-/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
namespace PMix.Lebesgue

def partialMixing (T : ℝ → ℝ) (α : ℝ) : Prop :=
  ∀ A B : Set ℝ, NullMeasurableSet A μ → NullMeasurableSet B μ →
    α * μ.real A * μ.real B ≤ liminf (fun n : ℕ ↦ μ.real (A ∩ (T^[n]) ⁻¹' B)) atTop

def partialRigidity (T : ℝ → ℝ) (β : ℝ) : Prop :=
  ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧
    ∀ A : Set ℝ, NullMeasurableSet A μ →
      β * μ.real A ≤ liminf (fun j ↦ μ.real (A ∩ (T^[q j]) ⁻¹' A)) atTop

variable {T : ℝ → ℝ} {α β : ℝ} {A B A' B' : Set ℝ}

theorem correlations (hT : MeasurePreserving T μ μ) (ha : A =ᵐ[μ] A') (hb : B =ᵐ[μ] B') :
    corr T A B = corr T A' B' := by
  funext n
  apply measureReal_congr
  filter_upwards [ha,(hT.iterate n).quasiMeasurePreserving.preimage_ae_eq hb] with x hx hy
  exact congrArg₂ And hx hy

theorem pm_iff (hT : MeasurePreserving T μ μ) : PM T α ↔ partialMixing T α := by
  constructor
  · rintro h A B ⟨A',hA,ha⟩ ⟨B',hB,hb⟩
    change α * μ.real A * μ.real B ≤ liminf (corr T A B) atTop
    rw [measureReal_congr ha,measureReal_congr hb,correlations hT ha hb]
    exact h _ _ hA hB
  exact fun h A B hA hB ↦ h A B hA.nullMeasurableSet hB.nullMeasurableSet

theorem pr_iff (hT : MeasurePreserving T μ μ) : PR T β ↔ partialRigidity T β := by
  constructor
  · rintro ⟨q,hq,h⟩
    refine ⟨q,hq,?_⟩
    rintro A ⟨A',hA,ha⟩
    change β * μ.real A ≤ liminf (fun j ↦ corr T A A (q j)) atTop
    rw [measureReal_congr ha,correlations hT ha ha]
    exact h _ hA
  rintro ⟨q,hq,h⟩
  exact ⟨q,hq,fun A hA ↦ h A hA.nullMeasurableSet⟩

end PMix.Lebesgue
