module

public import IET.LocalEvaluation

/-! # The measurable family of laws on the positive twist event -/

@[expose] public section
noncomputable section
namespace IET.Chart.Dynamics.Mark

open IET.Clock IET.Boundary IET.Prefix IET.Hierarchy Filter MeasureTheory Set Mixing ProbabilityTheory
open IET.QuotientLine
open scoped Topology Classical Matrix

variable {T : ℝ → ℝ} {ι : Type} [Fintype ι] {σ : Measure Frequency}
  {m c : ℝ} {N k a t : ℕ} {M : Mark T ι σ m c N k a t}

local notation "Ω" => X T ι σ m c N
local notation "Y" => Phase (Lattice a)
local notation "H" => Phase (Lattice t)

local instance (k : ℕ) : Countable (Multiplicative (Lattice k)) :=
  Multiplicative.ofAdd.surjective.countable

namespace Pairing

variable [Fact (0 < c)] {μ : Measure (X T ι σ m c N)} {L : ℝ}
variable (P : M.Pairing μ L)

local notation "Λ" => Clock.uniform (Lattice t)


def event (x : Ω) := {z : Y | 0 < (P.mass (x,z)).re}

theorem event_measurable : MeasurableSet {p | 0 < (P.mass p).re} :=
  measurableSet_lt measurable_const (Complex.continuous_re.measurable.comp P.measurable)

theorem measurable_event (x : Ω) : MeasurableSet (P.event x) :=
  measurable_prodMk_left P.event_measurable

def positiveKernel : Kernel Ω Y where
  toFun x := (M.kernel x).restrict (P.event x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun u hu => ?_
    simp_rw [Measure.restrict_apply hu]
    exact Kernel.measurable_kernel_prodMk_left
      ((measurable_snd hu).inter P.event_measurable)

instance : IsFiniteKernel P.positiveKernel where
  exists_univ_le := by
    refine ⟨1,ENNReal.one_lt_top,fun x => ?_⟩
    change (M.kernel x).restrict (P.event x) univ ≤ 1
    exact (Measure.restrict_le_self _).trans (measure_univ.le)

def κ : Kernel Ω (Y × H) := P.positiveKernel ×ₖ Kernel.const Ω Λ

instance : IsFiniteKernel P.κ := by unfold κ; infer_instance

theorem κ_apply (x : Ω) : P.κ x = ((M.kernel x).restrict (P.event x)).prod Λ := by
  rw [κ, Kernel.prod_apply]
  rfl

theorem κ_le (x : Ω) : P.κ x ≤ (M.kernel x).prod Λ := by
  rw [P.κ_apply]
  exact Measure.prod_mono Measure.restrict_le_self le_rfl

theorem κ_pos : ∀ᵐ x ∂μ, 0 < P.κ x univ := by
  filter_upwards [P.positive] with x hx
  rw [P.κ_apply, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
    measure_univ,mul_one]
  exact hx

def clean (p : (Ω × Y) × H) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (P.integrable i j).aestronglyMeasurable.mk _ p

theorem clean_measurable (i j : ι) : Measurable (fun p => P.clean p i j) :=
  (P.integrable i j).aestronglyMeasurable.stronglyMeasurable_mk.measurable

theorem clean_eq : P.clean =ᵐ[(μ ⊗ₘ M.kernel).prod Λ] P.G := by
  have h : ∀ᵐ p ∂(μ ⊗ₘ M.kernel).prod Λ, ∀ i j, P.clean p i j = P.G p i j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      (P.integrable i j).aestronglyMeasurable.ae_eq_mk.symm
  exact h.mono fun p hp => Matrix.ext hp

/-- Remove the width gauge and the invariant scalar at the same time,
using a jointly measurable representative. -/
def J (x : Ω) (y : Y × H) : Matrix ι ι ℂ :=
  (P.mass (x,y.1))⁻¹ • Mass.ungauge (state x).L.w (P.clean ((x,y.1),y.2))

theorem measurable_J (i j : ι) :
    Measurable (fun p : Ω × (Y × H) => P.J p.1 p.2 i j) := by
  have hp : Measurable (fun p : Ω × (Y × H) => (p.1,p.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have hs : Continuous (fun x : Ω => Mass.scale (state x).L.w i j) := by
    exact ((continuous_width i).sqrt.mul (continuous_width j).sqrt).inv₀
      (fun x => (mul_pos (Real.sqrt_pos_of_pos ((state x).L.pos i))
        (Real.sqrt_pos_of_pos ((state x).L.pos j))).ne')
  exact (P.measurable.comp hp).inv.mul
    ((Complex.continuous_ofReal.comp hs).measurable.comp measurable_fst |>.mul
      ((P.clean_measurable i j).comp (hp.prodMk measurable_snd.snd)))

end Pairing
end IET.Chart.Dynamics.Mark
end
