module

public import PCoeff.AxisConstraints

/-! # All geometric profile tests are measurable and stabilize -/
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


namespace Axis
open Real
variable {η K : ℝ} {m n : ℕ} {a₁ t₁ : ℝ → ℝ}

variable {l r : ℕ × ℕ} {f g : ℝ → ℝ} {U V : ℝ → Prop}

variable {Ω : Type*} [MeasurableSpace Ω] {H : Ω → ℝ} {H₁ H₂ : Ω → ℝ}
    {B₁ B₂ : Ω → Prop} {γ : ℝ → Ω}
variable {J J₁ J₂ G₁ : Ω → Set ℝ}
open Defect.Riding PMix.Zip
variable {Z₁ X₁ : Ω → Fin k → ℝ}

open Plume
variable {P : Plan k}


theorem Forms.positive (hx : Forms K η γ X₁) (sl : Slice K η) :
    Decided γ (fun b ↦ ∀ m, 0 < X₁ b m) :=
  all_of (R:=fun i b ↦ 0 < X₁ b i) fun _ ↦ (scalar ..).lt (hx _) sl

theorem chart_profile (hx : Forms K η γ X₁) (hz : Forms K η γ Z₁) (sl : Slice K η)
    (p : Rows (Fin k)) (P : Plan k) (hb : Form K η γ H) :
    Decided γ (fun b ↦ P.Profile p (H b) (X₁ b) (Z₁ b)) := by
  have hw := ((hx P.win).window sl 1 2).and (((hz P.win).abs sl).le (scalar K η γ 4) sl)
  have hm := (((scalar K η γ 2).mul hb).lt (hx P.main) sl).and
    (((hx P.main).le (scalar K η γ 1) sl).and (((hz P.main).abs sl).le (scalar K η γ 4) sl))
  have hr := every (R:=fun m b ↦ X₁ b P.pivot ≤ X₁ b m ∧ X₁ b m ≤ 4*H b) P.rare
    fun m _ ↦ ((hx P.pivot).le (hx m) sl).and ((hx m).le ((scalar ..).mul hb) sl)
  have hs (S : Finset (Fin k)) :=
    ((hx P.main).mul ((hz.linear (gather S)).abs sl)).le hb sl
  have he := every (R:=fun m b ↦ height p (Z₁ b) m * X₁ b m ≤ H b ∧
      |Z₁ b m| * X₁ b m ≤ H b) P.outer fun m _ ↦
    ((((hz.high p) m).mul (hx m)).le hb sl).and ((((hz m).abs sl).mul (hx m)).le hb sl)
  refine ((hx.positive sl).and ((hz.closure sl p).and (hw.and (hm.and
    (hr.and ((hs P.rare).and ((hs P.rest).and he))))))).congr ?_
  intro b
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
  rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
