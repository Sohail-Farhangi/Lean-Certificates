module

public import PCoeff.PrincipalPick

/-! # Separation stronger than the natural profile cutoff -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Riding

open Prism.Hinge.Strand PMix.Sectors
variable {H : Motion X} {B C : List (Fin k)} {o : Fin k}

open Prism.Hinge
variable {c : ℝ} {U V : List (Fin k)}

open Absolute.Frame PMix.Window
variable {n m₁ : Fin k}

omit [MeasurableEq X] [IsFiniteMeasure μ]

namespace Ports
open Prism
variable {l h : Fin k}

open Barrier
variable {ε : ℝ}

variable (T : Deal p x z i B C ε)

include T

theorem Deal.separated (ht : 0 ≤ ∑ m, z m) (hn : C ≠ []) (hf : Solitary p)
    (hu : ε = u * (height p z ⬝ᵥ x)) (hi : 1 < x i) (hu₀ : 0 < u)
    (h : (x,z) ∉ Cavity.compacted p i ((1+2*(4*slack k+1))*u)) :
    4*k*ε < spanLen C x * L p z i ∧ 4*slack k*u < spanLen C x := by
  have hk := slack_pos k
  have ha : (4*slack k+1)*ε < height p z i * spanLen C x := by
    by_contra! he
    exact h (T.small_envelope hf hn ht hu (by positivity) he)
  have hh := T.winner
  rw [height_roof,roof] at ha
  have hd : 4*slack k*ε < spanLen C x * L p z i := by linarith only [ha,hh]
  constructor
  · have hs : (k:ℝ) ≤ slack k := by unfold slack; linarith only [Nat.cast_nonneg (α:=ℝ) k]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (by norm_num)) T.positive) hd
  have hp : 0 < L p z i := pos_of_mul_pos_right
    ((mul_nonneg (by positivity) T.positive).trans_lt hd) (spanLen_nonneg C T.pos)
  have he : L p z i ≤ height p z ⬝ᵥ x := by
    have hm : L p z i ≤ height p z i := by
      rw [height_roof,roof]
      linarith only [show 0 ≤ -R p z i from T.room.2 i]
    exact hm.trans ((le_mul_of_one_le_right (height_nn T.room i) hi.le).trans
      (Finset.single_le_sum (f:=fun j ↦ height p z j * x j)
        (fun j _ ↦ mul_nonneg (height_nn T.room j) (T.pos j).le) (Finset.mem_univ i)))
  rw [hu,← mul_assoc] at hd
  exact lt_of_mul_lt_mul_right
    ((mul_le_mul_of_nonneg_left he (show 0 ≤ 4*slack k*u by positivity)).trans_lt hd) hp.le

end Ports

end Riding

end Defect

end PMix.Fixed
