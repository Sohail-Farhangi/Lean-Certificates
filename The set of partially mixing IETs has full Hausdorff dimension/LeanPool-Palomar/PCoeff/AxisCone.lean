module

public import PCoeff.AxisStrict

/-! # Conical constraints are finite tests -/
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


theorem Forms.strict_flag (hz : Forms K η γ Z₁) (sl : Slice K η)
    (D : (Fin k → ℝ) →ₗ[ℝ] ℝ) :
    Decided γ (fun b ↦ strict D (Z₁ b)) :=
  (decision γ (D=0)).or ((scalar ..).lt (hz.linear D) sl)

theorem Forms.inside (hz : Forms K η γ Z₁) (sl : Slice K η) (p : Rows (Fin k)) :
    Decided γ (fun b ↦ Z₁ b ∈ interior (cone p)) := by
  have ht := all_of (R:=fun i b ↦ strict (readFlag p.top i) (Z₁ b))
    fun i ↦ hz.strict_flag sl _
  have hb := all_of (R:=fun i b ↦ strict (-readFlag p.bottom i) (Z₁ b))
    fun i ↦ hz.strict_flag sl _
  refine (ht.and hb).congr fun b ↦ ?_
  simp only [strict_iff]
  rw [← eventually_all,← eventually_all,← eventually_and,mem_interior_iff_mem_nhds]
  rfl

theorem Forms.closure (hz : Forms K η γ Z₁) (sl : Slice K η) (p : Rows (Fin k)) :
    Decided γ (fun b ↦ Z₁ b ∈ cone p) :=
  (all_of (R:=fun i b ↦ 0 ≤ L p (Z₁ b) i) fun i ↦ (scalar ..).le (hz.left p i) sl).and
    (all_of (R:=fun i b ↦ 0 ≤ -PMix.Zip.R p (Z₁ b) i) fun i ↦
      (scalar ..).le (hz.right p i).neg sl)

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
