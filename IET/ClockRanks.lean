module

public import IET.ClockMeasurable
public import IET.ClockTransport
public import Mathlib.Dynamics.Ergodic.Function

/-!
# The ranks over the ergodic base

The integer heights realizing a chart may vary nonmeasurably with the
chart. Only the eventual height tests and real periods are assumed
measurable. All three quotient ranks are invariant along a clock arrow.
-/

@[expose] public section
noncomputable section

namespace IET.Clock

open Filter MeasureTheory Module

variable {G H X : Type*} [AddCommGroup G] [AddCommGroup H]
    {h : ℕ → G →+ ℤ} {k : ℕ → H →+ ℤ} {D : H ≃+ G}

theorem Relates.stable_map (d : Relates h k D) :
    (stable k).map D.toAddMonoidHom = stable h := by
  apply AddSubgroup.ext
  intro x
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact (d.stable_iff a).mp ha
  · intro hx
    exact ⟨D.symm x,(d.stable_iff _).mpr (by rw [D.apply_symm_apply]; exact hx),
      D.apply_symm_apply _⟩

def Relates.diffuse (d : Relates h k D) : Diffuse k ≃+ Diffuse h :=
  QuotientAddGroup.congr _ _ D d.stable_map

def ranks (h : ℕ → G →+ ℤ) (r : G →+ ℝ) : ℕ × ℕ × ℕ :=
  (finrank ℤ (Full h), finrank ℤ (Diffuse h), finrank ℤ (Times r))

theorem Arrow.ranks_eq {r : G →+ ℝ} {r' : H →+ ℝ} {b : ℝ}
    (A : Arrow h k D r r' b) : ranks k r' = ranks h r :=
  Prod.ext A.relates.full.toIntLinearEquiv.finrank_eq
    (Prod.ext A.relates.diffuse.toIntLinearEquiv.finrank_eq A.time.toIntLinearEquiv.finrank_eq)

variable [MeasurableSpace X] [Countable G] [Module.Finite ℤ G]
    (b : X → ℕ → G →+ ℤ) (r : X → G →+ ℝ)

theorem ranks_ae_constant {μ : Measure X} {T : X → X} (hT : Ergodic T μ)
    (hm : ∀ a z, Measurable fun x => ∀ᶠ n in atTop, b x n a = z)
    (hr : ∀ a, Measurable fun x => r x a)
    (hA : ∀ᵐ x ∂μ, ∃ (D : G ≃+ G) (c : ℝ), Arrow (b x) (b (T x)) D (r x) (r (T x)) c) :
    ∃ R : ℕ × ℕ × ℕ, ∀ᵐ x ∂μ, ranks (b x) (r x) = R := by
  have hg : Measurable (fun x => ranks (b x) (r x)) :=
    measurable_marks_choices b r hm hr
      (fun A B C => (finrank ℤ (G ⧸ A),finrank ℤ (G ⧸ B),finrank ℤ (G ⧸ C)))
  apply hT.ae_eq_const_of_ae_eq_comp₀ hg.nullMeasurable
  filter_upwards [hA] with x hx
  obtain ⟨_,_,A⟩ := hx
  exact A.ranks_eq

end IET.Clock

end
