module

public import PCoeff.WindBlock
public import PCoeff.DefectPassages

/-! # Incompatibility with another column throughout its interior -/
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


namespace Windward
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


theorem incompatible (Z : Floor W p x z d P) (hs : Simple p)
    (hx : Independent x) (hi : Terminal p.top l ∨ Terminal p.bottom l)
    (hn : 0 < N) (hj : l ≠ j) (hu : u ∈ Ico 0 (x j))
    (hv : u + -(N:ℝ)*p.jump x l ∈ Ico 0 (x j))
    (hy : y ∈ Ico 0 (height p z j)) :
    P (L p x j+u) y ∈ miss W (-(N:ℝ)*p.jump x l) (-(N:ℝ)*height p z l) := by
  intro he
  rw [Z.along j _ _ _ hu hv (by rw [← height_roof]; exact hy),
    neg_mul (N:ℝ) (height p z l),W.V.neg,Equiv.eq_symm_apply] at he
  have hh := congrArg (W.V.move (-y)) he
  rw [Z.up,Z.up,Z.up,add_neg_cancel,show y+N*height p z l + -y = N*height p z l by ring] at hh
  obtain ⟨o,_,ho⟩ := Finset.exists_min_image Finset.univ (height p z) ⟨j,Finset.mem_univ j⟩
  obtain ⟨n,hn'⟩ := exists_nat_gt (N*height p z l / height p z o)
  have hp := piece_subset_base Z.valid.1 (fun m ↦ (Z.valid.2.2 m).1) Z.widths j
  obtain ⟨V,hV,_⟩ := Z.passages (hp (cell_piece hv)) (hp (cell_piece hu))
    (fun a ↦ ho a (Finset.mem_univ a)) (mul_nonneg (Nat.cast_nonneg _) (Z.high l).le)
    ((div_lt_iff₀ (Z.high o)).mp hn') hh
  exact hj (block Z.valid Z.widths Z.high hs hx hi hn (cell_piece hv) (cell_piece hu) hV
    (by ring))

end Windward
end Riding
end Defect
end PMix.Fixed
