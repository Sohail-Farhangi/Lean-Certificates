module

public import PCoeff.CoveSides

/-! # Two exterior labels with the lower row ending at the upper origin -/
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

namespace Sea
variable {D E : Set ℝ} {A : ℝ}

open Ports Prism Prism.Hinge.Strand.Cord
variable {l h : Fin k} {B₁ B₂ : List (Fin k)}

namespace Cove
variable {τ ρ : ℝ} {W D₁ D₂ : List (Fin k)} {d₀ : Fin k → Fin k → Prop}


structure Rails (p : Rows (Fin k)) (i j : Fin k) (U V B : List (Fin k)) : Prop where
  valid : p.Valid
  top : p.top = (j::U)++i::V
  bot : p.bottom = (i::B)++[j]

theorem full_len (hn : W.Nodup) (ha : ∀ i, i ∈ W) : W.length = k := by
  rw [← List.toFinset_card_of_nodup hn,
    show W.toFinset = Finset.univ by ext i; simp [ha],Finset.card_univ,Fintype.card_fin]

namespace Rails
variable (L₀ : Rails p i j U V B)
include L₀

theorem size : U.length + V.length + 2 = k ∧ B.length + 2 = k := by
  have h₁ := full_len L₀.valid.1 (fun m ↦ (L₀.valid.2.2 m).1)
  have h₂ := full_len L₀.valid.2.1 (fun m ↦ (L₀.valid.2.2 m).2)
  simp [L₀.top] at h₁
  simp [L₀.bot] at h₂
  omega

theorem span (z : Fin k → ℝ) : spanLen B z = spanLen U z + spanLen V z := by
  have he : p.top.Perm p.bottom := (List.perm_ext_iff_of_nodup L₀.valid.1 L₀.valid.2.1).mpr
    (fun m ↦ iff_of_true (L₀.valid.2.2 m).1 (L₀.valid.2.2 m).2)
  have ht : spanLen p.top z = spanLen p.bottom z := (he.map z).sum_eq
  rw [L₀.top,L₀.bot,spanLen_append,spanLen_append] at ht
  simp only [spanLen,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at ht ⊢
  linarith

theorem upper_path : Path (After p.top) j (j::U) i :=
  segment (A:=[]) (B:=V) L₀.top L₀.valid.1

theorem lower_path : Path (After p.bottom) i (i::B) j :=
  segment (A:=[]) (B:=[]) L₀.bot L₀.valid.2.1

end Rails

end Cove

end Sea
end Riding
end Defect
end PMix.Fixed
