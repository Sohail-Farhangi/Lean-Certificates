module

public import PCoeff.TrapMiss
public import PCoeff.TrapSum

/-! # Choosing a common small gate frequency -/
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


def CheapTests (W : Wings S K L T n) (c R : ℝ) :=
  ∀ H j, ((tests W H c j).card:ℝ) ≤ R * exp j

theorem cheap (W : Wings S K L T n) :
    ∃ c R, 0 < c ∧ 0 < R ∧ CheapTests W c R := by
  obtain ⟨c,R,hc,hr,he⟩ := normals_bound S.base.dim
    (show 0 < W.test.test.B by linarith [W.test.test.two]) (by norm_num : (0:ℝ)<2)
  refine ⟨c,R,hc,hr,fun H j ↦ ?_⟩
  rw [← mul_le_mul_iff_left₀ (Real.exp_pos (-(2:ℝ)*j))]
  apply (he (Wings.future H) j j (Wings.prod H 1 j)).trans_eq
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem cost_nn (hM : 0 < M) : 0 ≤ doubleCost (p+2) Q.R M := by
  have hh := Q.scale.radius
  unfold doubleCost
  positivity

theorem error_nn :
    0 ≤ tailCost (p+2) Q.D Q.R Q.M :=
  Q.scale.cost_nn _ ((norm_nonneg (Z.score (m*u) u)).trans Q.charge.1.1)

end Bridge

end Mosaic

end PMix.Fixed
