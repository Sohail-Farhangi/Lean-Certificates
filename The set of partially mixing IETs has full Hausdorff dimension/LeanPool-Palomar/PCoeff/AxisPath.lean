module

public import PCoeff.AxisOverlap
public import PCoeff.AxisDecision

/-! # Curves of normalized test points -/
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


def path (P : Plan k) (K η : ℝ) (y : Joint k) (u : ℝ) : ℝ × Joint k :=
  (u,P.chart (width η u) (tilt K η u) y)

theorem path_first (sl : Slice K η) (P : Plan k) (y : Joint k) :
    Form K η (path P K η y) Prod.fst := ⟨measurable_fst,parameter sl⟩

theorem path_x (P : Plan k) (K η : ℝ) (y : Joint k) :
    Forms K η (path P K η y) (fun b ↦ b.2.1) := by
  intro i
  refine ⟨(measurable_pi_apply i).comp (measurable_fst.comp measurable_snd),?_⟩
  change Poly K η (fun u ↦ P.expand (width η u) (tilt K η u) y.1 i)
  simp_rw [Plan.expand_at,Plan.horizontal]
  split_ifs
  · exact const ..
  · exact ((width_poly K η).mul (tilt_poly K η)).mul (const ..)
  exact (width_poly K η).mul (const ..)

theorem path_z (P : Plan k) (K η : ℝ) (y : Joint k) :
    Forms K η (path P K η y) (fun b ↦ b.2.2) := by
  intro i
  refine ⟨(measurable_pi_apply i).comp (measurable_snd.comp measurable_snd),?_⟩
  change Poly K η (fun u ↦ P.lift (tilt K η u) y.2 i)
  let F (u) := P.rise (tilt K η u) y.2
  have hp (m : Fin k) : Poly K η (fun u ↦ F u m) := by
    simp only [F,Plan.rise_at,Plan.vertical]
    split_ifs
    · exact (tilt_poly K η).mul (const ..)
    exact const ..
  simp only [Plan.lift,LinearMap.comp_apply,reflect_at,gather_at]
  split_ifs
  · exact (Axis.sum (f:=fun m u ↦ F u m) _ fun m _ ↦ hp m).neg
  exact hp i

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
