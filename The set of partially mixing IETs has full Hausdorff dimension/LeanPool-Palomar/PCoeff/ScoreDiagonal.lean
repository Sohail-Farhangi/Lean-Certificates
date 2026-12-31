module

public import PCoeff.ScoreThree

/-! # Strict positivity against the transported width -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
variable {k n m : ℕ} {r p : Rows (Fin k)} {A J l b q : List (Arrow (Fin k))}
  {x y z v f τ : Space k} {s t u a c d D R M δ : ℝ} {i j w o : Fin k}
  {U V : List (Fin k)} {H : Block p A J 1}

variable (C : Return.Cut p A J) (hs : Standard p) (hb : Bent p) (hw : Swept p A)

namespace Bridge
variable {I : Marks p} (Z : Bridge p A J I)

open Incidence

variable {X Y E : Set (Space k)} {μ ν : Measure (Space k)} {ε V₀ : ℝ}


theorem diagonal (hp : p.Valid) (x : Space k) :
    height p x ⬝ᵥ x = 0 := by
  have h : height p x ⬝ᵥ x = -(height p x ⬝ᵥ x) := by
    conv_lhs =>
      rw [← applied,← Matrix.dotProduct_mulVec,← vecMul_transpose,skew hp,
        vecMul_neg,applied,dotProduct_neg,dotProduct_comm]
  linarith only [h]

theorem penalty_pos (he : I.A ≠ I.B) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    0 < penalty p I.a I.b x y := by
  obtain ⟨i,j,h⟩ := separated he
  have nn (a) : 0 ≤ mismatch p I.a I.b x a := by
    exact Finset.sum_nonneg fun b _ ↦ ite_nonneg ((hx b).le) le_rfl
  apply Finset.sum_pos'
  · exact fun a _ ↦ ite_nonneg (mul_nonneg (nn a) (hy a).le) le_rfl
  refine ⟨i,Finset.mem_univ _,?_⟩
  rw [ite_eq_left h.two]
  refine mul_pos (Finset.sum_pos' (fun b _ ↦
    ite_nonneg ((hx b).le) le_rfl) ?_) (hy i)
  exact ⟨I.a,Finset.mem_univ _,by rw [ite_eq_left ⟨h.one,h.ab⟩]; exact hx _⟩

end Bridge

end Mosaic

end PMix.Fixed
