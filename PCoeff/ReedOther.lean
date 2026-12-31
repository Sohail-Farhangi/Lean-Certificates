module

public import PCoeff.ReedBack
public import PCoeff.ChimeWrap
public import PCoeff.MosaicPreserves

/-! # The complement of a letter in one full strip -/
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


namespace Reed
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ}

open Windward
variable {n₂ : ℤ} {ε : ℝ}

open Gust Meter
variable {s₂ t₂ t₁ : ℝ} {j₁ : ℤ}

open Chime Mosaic
variable {m₂ m₃ : ℤ}


theorem another (h : Rail p i) (hx : ∀ i, 0 < x i) (hg : 0 < |p.jump x i|)
    (hj : j ≠ i) (ha : a-L p x j = m₂*p.jump x i)
    (hu : u ∈ Ico (a+x j) (a+|p.jump x i|)) :
    ∃ l, l ≠ i ∧ l ≠ j ∧ ∃ v ∈ piece p.top x l, ∃ n : ℤ, v = u+n*p.jump x i := by
  obtain ⟨v,hv,n,hn⟩ := Chime.wrap hg 0 0 u
  rw [zero_add] at hv hn
  rw [gap h hx] at hv hu hg
  have hb : v ∈ base x := by
    rw [base,Set.mem_Ico,← h.last_eq]
    exact ⟨hv.1,hv.2.trans (lt_add_of_pos_right _ (hx i))⟩
  rw [← (raw_partition hx h.ok.1 (fun j ↦ (h.ok.2.2 j).1)).2] at hb
  obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hb
  refine ⟨l,?_,?_,v,hl,n,by linarith only [hn]⟩
  · rintro rfl
    exact hv.2.not_ge hl.1
  rintro rfl
  change L p x l ≤ v ∧ v < L p x l + x l at hl
  have hh : v-L p x l = u-a - ((n+m₂:ℤ):ℝ)*L p x i := by
    rw [jump h] at hn ha
    rw [Int.cast_add,add_mul]
    linarith only [hn,ha]
  rcases lt_or_ge 0 (n+m₂) with h'|h'
  · have ht : L p x i ≤ ((n+m₂:ℤ):ℝ)*L p x i :=
      le_mul_of_one_le_left hg.le (by exact_mod_cast (show (1:ℤ) ≤ n+m₂ by omega))
    linarith only [hl.1,hu.2,hh,ht]
  have ht : ((n+m₂:ℤ):ℝ)*L p x i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (by exact_mod_cast h') hg.le
  linarith only [hl.2,hu.1,hh,ht]

end Reed
end Riding
end Defect
end PMix.Fixed
