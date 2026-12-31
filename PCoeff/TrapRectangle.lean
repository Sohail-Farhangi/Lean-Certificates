module

public import PCoeff.TrapPrice
public import PCoeff.TrapGeometric

/-! # Restricted mass of one representative and normal -/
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

open PMix.Window.Gate
open Real (exp)
variable {H : ℤ → Box S} {β : ℝ}

variable {Z : Shaft S} {W : Wings S K L T n} {C : ℝ} (Q : Aligned Z W m u)
  (P : Representatives W C j)

variable {J b : ℕ}


def measured (Q : Aligned Z W m u) (b : ℕ) :=
  fog Q.μ Q.ν (Z.score (m*u) u) b

theorem rectangle (i : P.Idx) (v : Row S.base.dim)
    (hM : 0 < M) (ht : width e ≤ thickness T j) (hb : e ≤ b)
    (he : ∀ x ∈ Q.X, |reduced S x ⬝ᵥ v| ≤ 5*coeff S →
      Cross (Z.score (m*u) u x) (normalMap S (Z.center m) (unit v)) M) :
    (measured Q b).real ((P.box i ∩ watch S v) ×ˢ failAt (Z.center m) v T j) ≤
      Q.μ.real (P.box i) * (Q.D * (width e)^(-(L/n))*doubleCost (p+2) Q.R M*thickness T j) +
      tailCost (p+2) Q.D Q.R Q.M * Incidence.shrink^e := by
  have hl := ((P.opens i).inter (watch_open v)).measurableSet
  have hr := (fail_open (Z.center m) v T j).measurableSet
  have hA : failAt (Z.center m) v T j ⊆ band (normalMap S (Z.center m) (unit v)) (thickness T j) :=
    fun y h ↦ (show |normalMap S (Z.center m) (unit v) y| < thickness T j from h).le
  rw [measured,fog_rect hl hr]
  apply (rect Q.scale Q.left Q.right Q.charge.1 hl hr hA ht hb
    (M:=M) (fun _ hx ↦ he _ hx.1 ((show |reduced S _ ⬝ᵥ v| < 5*coeff S from hx.2.2).le))).trans
  have h₁ := Q.scale.bound
  have h₂ := width_pos e
  have h₃ := cost_nn Q hM
  have h₄ := thickness_pos T j
  exact add_le_add (mul_le_mul_of_nonneg_right
    (measureReal_mono inter_subset_left) (by positivity)) le_rfl

end Bridge

end Mosaic

end PMix.Fixed
