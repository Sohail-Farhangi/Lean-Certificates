module

public import PCoeff.TrapRectangle

/-! # One-scale mass cost of all failures -/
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


def allowance (Q : Aligned Z W m u) (R M : ℝ) :=
  R * (4*Q.D*doubleCost (p+2) Q.R M + tailCost (p+2) Q.D Q.R Q.M)

theorem allowance_nn (hM : 0 < M) (hR : 0 < R) :
    0 ≤ allowance Q R M := by
  have h₁ := Q.scale.bound
  have h₂ := cost_nn Q hM
  have h₃ := error_nn Q
  unfold allowance
  positivity

theorem mass_event (hM : 0 < M) (hR : 0 < R) (hs : Schedule C L T J n)
    (hc : CheapTests W c R) (hb : J*n*j ≤ b)
    (he : ∀ H, W.Joined H → ∀ v ∈ tests W H c j, ∀ x ∈ Q.X, |reduced S x ⬝ᵥ v| ≤ 5*coeff S →
      Cross (Z.score (m*u) u x) (normalMap S (Z.center m) (unit v)) M) :
    (measured Q b).real (event (Z.center m) P c) ≤ allowance Q R M * (1/2)^j := by
  have h₁ := Q.scale.bound
  have h₂ := cost_nn Q hM
  have h₃ := error_nn Q
  have ht : width (J*n*j) ≤ thickness T j := hs.fine j
  have ha := width_pos (J*n*j)
  have h₄ := thickness_pos T j
  have h₅ := shrink_pos
  have hp := (P.overlap Q.μ inferInstance Q.left.mass).trans (two_exp j)
  apply le_trans _ (hs.price j h₁ h₂ hR.le h₃)
  unfold event
  refine sum_cover _ (fun i ↦ Q.μ.real (P.box i)) (fun i ↦ tests W (P.path i) c j)
    (fun i v ↦ (P.box i ∩ watch S v) ×ˢ failAt (Z.center m) v T j)
    (fun _ ↦ measureReal_nonneg) ?_ ?_ (by positivity) hp P.bound (fun i ↦ hc (P.path i) j)
    (fun i v hv ↦ rectangle Q P i v hM ht hb (he _ (P.good i) v hv))
  · change 0 ≤ Q.D * width (J*n*j)^(-(L/n))*doubleCost (p+2) Q.R M*thickness T j
    positivity
  positivity

end Bridge

end Mosaic

end PMix.Fixed
