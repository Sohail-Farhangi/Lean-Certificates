module

public import PCoeff.AngleSize

/-! # Uniform angular bounds for every sufficiently long prefix -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial Radial.Plant PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
open Thread Thread.Wings Peak PMix.Lineage Tape
variable {p n m : ℕ} {π : Equiv.Perm (Fin (p+2))} {S : Shining π}
  {x y z v f τ : Space (p+2)} {s t u a c d D R M δ K L T : ℝ} {i j : Fin (p+2)}

open Incidence
namespace Bridge
variable (Z : Shaft S) (W : Wings S K L T n) {ε : ℝ}
  {X Y : Set (Space (p+2))} {μ ν : Measure (Space (p+2))}

open PMix.Wedge
variable {q : Box S} {v₀ w₀ : Row S.base.dim} {j e : ℕ}

open PMix.Window.Gate Real
variable {H : ℤ → Box S} {β : ℝ}


theorem approach (ht : 0 < T) (hδ : 0 < δ) :
    ∀ᶠ j : ℕ in atTop, ∀ H, W.Joined H → ∀ v ∈ tests W H c j,
      ∀ x, |reduced S x ⬝ᵥ v| ≤ 5*coeff S → |reduced S x ⬝ᵥ unit v| ≤ δ := by
  have he := tendsto_exp_atTop.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop ht)
  filter_upwards [eventually_ge_atTop W.N,he.eventually (eventually_ge_atTop (10*coeff S / δ))]
    with j hj h H hH v hv x hx
  have hf : 10*coeff S/δ ≤ exp (T*j) := h
  have ha := (div_le_iff₀ hδ).mp (hf.trans (magnitude W hH hj hv).le)
  have hb := norm_pos_iff.mpr (never_zero W hH hj hv)
  rw [unit,dotProduct_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hb),
    inv_mul_le_iff₀ hb]
  linarith only [ha,hx]

variable {Z : Shaft S} {W : Wings S K L T n} (Q : Aligned Z W m u)
theorem uniform_tests (c : ℝ) (ht : 0 < T) :
    ∃ M, 0 < M ∧ ∀ᶠ j : ℕ in atTop, ∀ H, W.Joined H → ∀ v ∈ tests W H c j,
      ∀ x ∈ Q.X, |reduced S x ⬝ᵥ v| ≤ 5*coeff S →
        Cross (Z.score (m*u) u x) (normalMap S (Z.center m) (unit v)) M := by
  obtain ⟨M,δ,hM,hδ,h⟩ := angle Q
  refine ⟨M,hM,?_⟩
  filter_upwards [eventually_ge_atTop W.N,approach W (c:=c) ht hδ] with j hj ha H hH v hv x hx he
  exact h x hx _ (unit_eq (never_zero W hH hj hv)) (ha H hH v hv x he)

end Bridge

end Mosaic

end PMix.Fixed
