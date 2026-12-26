module

public import IET.Mass
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Pullbacks on a partial tower

A piece records the change of variables from a normalized base at scale a
to a level of the original tower. No injectivity outside that base is
required. The pullback is extended by zero off the good part.
-/

@[expose] public section
noncomputable section

namespace IET.Local

open Filter MeasureTheory Set
open scoped InnerProductSpace ENNReal Function

variable {X Y κ : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ω : Measure Y} {a : ℝ} {D I : Set Y} {E J : Set X} {x : Y → X}

structure Piece (μ : Measure X) (ω : Measure Y) (a : ℝ)
    (D : Set Y) (x : Y → X) (E : Set X) : Prop where
  pos : 0 < a
  src : MeasurableSet D
  dst : MeasurableSet E
  meas : Measurable x
  scale : ENNReal.ofReal a • (ω.restrict D).map x = μ.restrict E

namespace Piece

theorem map_eq (p : Piece μ ω a D x E) :
    (ω.restrict D).map x = (ENNReal.ofReal a)⁻¹ • μ.restrict E := by
  rw [← p.scale, smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr p.pos).ne'
    ENNReal.ofReal_ne_top, one_smul]

theorem ae (p : Piece μ ω a D x E) {P : X → Prop} (h : ∀ᵐ z ∂μ, P z) :
    ∀ᵐ y ∂ω, y ∈ D → P (x y) := by
  rw [← ae_restrict_iff' p.src]
  apply ae_of_ae_map p.meas.aemeasurable
  rw [p.map_eq]
  exact Measure.ae_smul_measure (ae_restrict_of_ae h) _

theorem mem (p : Piece μ ω a D x E) (F : Lp ℂ 2 μ) :
    MemLp (D.indicator (F ∘ x)) 2 ω := by
  rw [memLp_indicator_iff_restrict p.src.nullMeasurableSet]
  apply MemLp.comp_of_map _ p.meas.aemeasurable
  rw [p.map_eq]
  exact ((Lp.memLp F).restrict E).smul_measure
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr p.pos).ne')

def fn (p : Piece μ ω a D x E) (F : Lp ℂ 2 μ) : Lp ℂ 2 ω := (p.mem F).toLp _

theorem fn_ae (p : Piece μ ω a D x E) (F : Lp ℂ 2 μ) :
    p.fn F =ᵐ[ω] D.indicator (F ∘ x) := MemLp.coeFn_toLp _

/-- Pullback on one level, zero-extended on the normalized base. -/
def pull (p : Piece μ ω a D x E) : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 ω where
  toFun := p.fn
  map_add' F G := by
    apply Lp.ext
    filter_upwards [p.fn_ae (F+G), p.ae (Lp.coeFn_add F G), p.fn_ae F, p.fn_ae G,
      Lp.coeFn_add (p.fn F) (p.fn G)] with y h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₅, Pi.add_apply, h₃, h₄]
    by_cases hy : y ∈ D
    · rw [indicator_of_mem hy, indicator_of_mem hy, indicator_of_mem hy, Function.comp_apply, h₂ hy]
      rfl
    · simp [hy]
  map_smul' c F := by
    apply Lp.ext
    filter_upwards [p.fn_ae (c • F), p.ae (Lp.coeFn_smul c F), p.fn_ae F,
      Lp.coeFn_smul c (p.fn F)] with y h₁ h₂ h₃ h₄
    by_cases hy : y ∈ D
    · simp [h₁, h₂ hy, h₃, h₄, hy]
    · simp [h₁, h₃, h₄, hy]

theorem pull_ae (p : Piece μ ω a D x E) (F : Lp ℂ 2 μ) :
    p.pull F =ᵐ[ω] D.indicator (F ∘ x) := p.fn_ae F

/-- Exact change of energy on a single level. -/
theorem energy (p : Piece μ ω a D x E) (F : Lp ℂ 2 μ) :
    a * ‖p.pull F‖ ^ 2 = ∫ z in E, ‖F z‖ ^ 2 ∂μ := by
  rw [← IET.Mass.integral_sq, ← p.scale, integral_smul_measure,
    ENNReal.toReal_ofReal p.pos.le, smul_eq_mul, integral_map (f := fun z => ‖F z‖ ^ 2) p.meas.aemeasurable
      ((Lp.stronglyMeasurable F).norm.pow 2).aestronglyMeasurable]
  congr 1
  rw [← integral_indicator p.src]
  apply integral_congr_ae
  filter_upwards [p.pull_ae F] with y hy
  by_cases h : y ∈ D <;> simp [hy, h]

/-- Total pullback energy is bounded by the original energy, even though
the partial towers need not cover the whole space. -/
theorem energy_sum [Fintype κ] {z : κ → Y → X} {B : κ → Set X}
    (p : ∀ l, Piece μ ω a D (z l) (B l)) (hd : Pairwise (Disjoint on B))
    (F : Lp ℂ 2 μ) : a * ∑ l, ‖(p l).pull F‖ ^ 2 ≤ ‖F‖ ^ 2 := by
  rw [Finset.mul_sum]
  simp_rw [energy]
  have hF := (Lp.memLp F).norm.integrable_sq
  rw [← integral_iUnion_fintype (fun l => (p l).dst) hd (fun _ => hF.integrableOn),
    ← IET.Mass.integral_sq F]
  exact setIntegral_le_integral hF (.of_forall fun _ => sq_nonneg _)

end Piece

/-- A complex-valued indicator as a vector. -/
def flag (μ : Measure X) [IsFiniteMeasure μ] (hE : MeasurableSet E) : Lp ℂ 2 μ :=
  indicatorConstLp 2 hE (measure_ne_top μ _) (1 : ℂ)

theorem flag_ae [IsFiniteMeasure μ] (hE : MeasurableSet E) :
    flag μ hE =ᵐ[μ] E.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn

theorem flag_energy [IsFiniteMeasure μ] (hE : MeasurableSet E) :
    ‖flag μ hE‖ ^ 2 = μ.real E := by
  have h := L2.inner_indicatorConstLp_one_indicatorConstLp_one (μ := μ) (𝕜 := ℂ) hE hE
    (measure_ne_top μ _) (measure_ne_top μ _)
  rw [inter_self, inner_self_eq_norm_sq_to_K] at h
  simpa [flag, ← Complex.ofReal_pow] using h

/-- Change of variables on a smaller reference branch of a good level. -/
theorem Piece.pair [IsFiniteMeasure μ] [IsFiniteMeasure ω]
    (p : Piece μ ω a D x E) (r : Piece μ ω a I x J) (hi : I ⊆ D) (F : Lp ℂ 2 μ) :
    (a : ℂ) * ⟪flag ω r.src, p.pull F⟫_ℂ = ⟪flag μ r.dst, F⟫_ℂ := by
  unfold flag
  rw [L2.inner_indicatorConstLp_one, L2.inner_indicatorConstLp_one, ← r.scale,
    integral_smul_measure, ENNReal.toReal_ofReal r.pos.le, Complex.real_smul,
    integral_map r.meas.aemeasurable (Lp.stronglyMeasurable F).aestronglyMeasurable]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (p.pull_ae F), ae_restrict_mem r.src] with y hy hy'
  rw [hy, indicator_of_mem (hi hy')]
  rfl

end IET.Local

end
