module

public import PCoeff.MeshArea

/-! # Limits of area and rescaled defect in the two-parameter corner -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}


def loadAt (p : Rows (Fin k)) (i j w : Fin k) (a u : ℝ) (x z : Fin k → ℝ) :=
  height p (pinch i w (u/a) z) ⬝ᵥ stretch j w a u x

theorem fee_cont (p : Rows (Fin k)) (i j w : Fin k) (x z : Fin k → ℝ) :
    Continuous (fun s ↦ fee p i j w s x z) := by
  have hh : Continuous (fun s ↦ pinch i w s z) := by
    simp_rw [pinch_eq]
    fun_prop
  have ht : Continuous (fun s ↦ height p (pinch i w s z) j) :=
    (continuous_apply j).comp ((row p).continuous_of_finiteDimensional.comp hh)
  unfold fee dotProduct
  apply continuous_finsetSum
  intro m _
  apply Continuous.mul _ continuous_const
  unfold rates
  split_ifs <;> first | exact ht | exact continuous_const

structure Corner (F₀ : Filter α) (b₀ u₀ : α → ℝ) : Prop where
  pos : ∀ t, 0 < b₀ t
  small : ∀ t, 0 < u₀ t
  lim : Tendsto b₀ F₀ (𝓝 0)
  rel : Tendsto (fun t ↦ u₀ t / b₀ t) F₀ (𝓝 0)

theorem Corner.tiny (h : Corner F₀ b₀ u₀) : Tendsto u₀ F₀ (𝓝 0) := by
  have hh := h.rel.mul h.lim
  simpa only [div_mul_cancel₀ _ (h.pos _).ne',zero_mul] using hh

theorem Corner.fee (h : Corner F₀ b₀ u₀) (p : Rows (Fin k)) (i j w : Fin k)
    (x z : Fin k → ℝ) :
    Tendsto (fun t ↦ Strand.fee p i j w (u₀ t / b₀ t) x z) F₀ (𝓝 (Strand.fee p i j w 0 x z)) :=
  ((fee_cont p i j w x z).tendsto _).comp h.rel

theorem Corner.area (h : Corner F₀ b₀ u₀) (L : Fan p i j w) (x z : Fin k → ℝ) :
    Tendsto (fun t ↦ loadAt p i j w (b₀ t) (u₀ t) x z) F₀ (𝓝 (basisFee i w x z)) := by
  have hh := (tendsto_const_nhds (x:=basisFee i w x z) |>.sub
    ((h.lim.mul (tendsto_const_nhds (x:=x i))).mul (tendsto_const_nhds (x:=z w)))).add
      (h.tiny.mul (h.fee p i j w x z))
  simp only [zero_mul,sub_zero,add_zero] at hh
  exact hh.congr ( fun t ↦ (area_balance L (h.pos t) x z (u₀ t)).symm)

end Strand

end Hinge

end Prism
end PMix.Fixed
