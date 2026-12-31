module

public import PCoeff.RidingSail

/-! # Unique rectangle coordinates -/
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


omit [MeasurableEq X] [IsFiniteMeasure μ]

theorem unique_of_le (Z : Floor W p x z d P)
    (ha : a ∈ piece p.top x i) (hb : b ∈ piece p.top x j)
    (ht : t ∈ Ico 0 (roof p z i)) (hs : s ∈ Ico 0 (roof p z j))
    (he : P a t = P b s) (hl : s ≤ t) : a = b ∧ t = s := by
  have hh : t-s ∈ Ico 0 (height p z i) := by
    rw [height_roof]
    exact ⟨sub_nonneg.mpr hl,by linarith only [ht.2,hs.1]⟩
  have hf := congrArg (W.V.move (-s)) he
  rw [Z.up,Z.up,add_neg_cancel,← sub_eq_add_neg] at hf
  obtain ⟨ha',ht'⟩ := Z.inject _ _ _ _ _ ha hb hh hf
  exact ⟨ha',sub_eq_zero.mp ht'⟩

theorem cell_piece (hu : u ∈ Ico 0 (x i)) :
    L p x i + u ∈ piece p.top x i :=
  ⟨le_add_of_nonneg_right hu.1,add_lt_add_right hu.2 _⟩

theorem unique (Z : Floor W p x z d P) (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x j))
    (hr : Here p z i r) (ht : Here p z j t)
    (he : cell P p x z i u r = cell P p x z j v t) : i = j ∧ u = v ∧ r = t := by
  have ha := cell_piece (p:=p) hu
  have hb := cell_piece (p:=p) hv
  have he' : L p x i + u = L p x j + v ∧ L p z i + r = L p z j + t := by
    rcases le_total (L p z j + t) (L p z i + r) with h|h
    · exact unique_of_le Z ha hb hr ht he h
    obtain ⟨h₁,h₂⟩ := unique_of_le Z hb ha ht hr he.symm h
    exact ⟨h₁.symm,h₂.symm⟩
  obtain ⟨h₁,h₂⟩ := he'
  rw [← h₁] at hb
  have hh := piece_unique Z.widths ha hb (Z.valid.2.2 i).1 (Z.valid.2.2 j).1
  subst j
  exact ⟨rfl,add_left_cancel h₁,add_left_cancel h₂⟩

end Riding

end Defect

end PMix.Fixed
