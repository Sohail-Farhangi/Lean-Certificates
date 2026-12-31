module

public import PCoeff.GullyDip

/-! # Small letters cannot camouflage a large exterior sum -/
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

namespace Shoal
variable {W : List (Fin k)} {c₀ : ℝ}

open Prism.Hinge.Strand.Basin.Moor.Loch.Point Cove
namespace Gully
variable {S Z : Finset (Fin k)} {τ : ℝ} {D₁ D₂ : List (Fin k)}


theorem trim_sum (hn : D₁.Nodup) (hc : 0 ≤ c) (hv : ∀ m ∈ S, |z m| ≤ c)
    (hd : |spanLen D₁ z| ≤ b) :
    |∑ m ∈ D₁.toFinset \ S, z m| ≤ b + k*c := by
  let F := D₁.toFinset ∩ S
  have hf : F ⊆ D₁.toFinset := Finset.inter_subset_left
  have ht : |∑ m ∈ F, z m| ≤ k*c := by
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply le_trans (Finset.sum_le_sum (g:=fun _ ↦ c)
      fun m hm ↦ hv m (Finset.mem_inter.mp hm).2)
    rw [Finset.sum_const,nsmul_eq_mul]
    have hF : F.card ≤ k := by simpa using Finset.card_le_univ F
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hF) hc
  have he : ∑ m ∈ D₁.toFinset \ S, z m = spanLen D₁ z - ∑ m ∈ F, z m := by
    rw [spanLen,← List.sum_toFinset _ hn,← Finset.sum_sdiff hf,add_sub_cancel_right]
    rw [show D₁.toFinset \ F = D₁.toFinset \ S by ext m; simp [F]]
  rw [he]
  exact (abs_sub _ _).trans (add_le_add hd ht)

end Gully

end Shoal


end Sea
end Riding
end Defect
end PMix.Fixed
