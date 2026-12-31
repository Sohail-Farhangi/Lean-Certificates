module

public import PCoeff.KeelTransfer
public import PCoeff.KeelAvoid

/-! # Reading the offset of a vertical flight that avoids an overlapping column -/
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


namespace Keel
variable {l : Fin k} {N : ℕ}


omit [MeasurableEq X] [IsFiniteMeasure μ]

theorem flight (Z : Floor W p x z d P) (hg : |p.jump x l| ≤ x l)
    (hK : ∀ j, M ≤ height p z j) (hu : u ∈ Ico 0 (x i))
    (hy : y ∈ Ico 0 (height p z i)) (ht : 0 ≤ t)
    (hn : y+t < N*M) (ha : Avoid W P p x z l t (P (L p x i+u) y)) :
    ∃ j v b, j ≠ l ∧ v ∈ Ico 0 (x j) ∧ b ∈ Ico 0 (height p z j) ∧
      Mute x l (v-u) ∧ W.V.move t (P (L p x i+u) y) = P (L p x j+v) b := by
  induction N generalizing t i u y with
  | zero => simp at hn; exact (hn.not_ge (add_nonneg hy.1 ht)).elim
  | succ N ih =>
    have hi := Avoid.other ht hu hy ha
    rcases lt_or_ge (y+t) (height p z i) with h|h
    · exact ⟨i,u,y+t,hi,hu,⟨add_nonneg hy.1 ht,h⟩,
        by rw [sub_self]; exact Mute.zero,Z.up ..⟩
    obtain ⟨o,a,ha',he,hf⟩ := step Z hu y
    have hb : 0 ≤ y+t-height p z i := sub_nonneg.mpr h
    have hh := ha.shift (sub_nonneg.mpr hy.2.le)
      (show height p z i-y+(y+t-height p z i) ≤ t by linarith)
    rw [hf] at hh

    have hz : (0:ℝ) ∈ Ico 0 (height p z o) := ⟨le_rfl,Z.high _⟩
    have ho := Avoid.other hb ha' hz hh
    have hd := transfer Z.valid Z.widths hg hi ho hu ha' he
    have hn' : 0+(y+t-height p z i) < N*M := by
      push_cast at hn
      linarith only [hn,hK i]
    obtain ⟨j,v,b,hj,hv,hb',hm,he'⟩ := ih ha' hz hb hn' hh
    refine ⟨j,v,b,hj,hv,hb',?_,?_⟩
    · rw [show v-u = v-a+(a-u) by ring]
      exact hm.add hd
    rw [← hf,← W.V.add,show height p z i-y+(y+t-height p z i) = t by ring] at he'
    exact he'

end Keel
end Riding
end Defect
end PMix.Fixed
