module

public import PCoeff.AxisKey
public import PCoeff.AxisCover

/-! # Section tests survive the standard area and width gauge -/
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

variable {F : ℝ → Set (Joint k)}

open Dock Defect.Riding.Barrier

def strip (p : Rows (Fin k)) (i : Fin k) (F : ℝ → Set (Joint k)) (u : ℝ) :=
  Dock.region p (F u) (readWidth i)

theorem on_strip (p : Rows (Fin k)) (i : Fin k) (h : Tests P K F) :
    Tests P K (strip p i F) := by
  intro η sl y
  have hx := path_x P K η y
  have hz := path_z P K η y
  exact ((hx.positive sl).and (hz.inside sl p)).and
    (((h _ sl y).and (((hz.high p).dot hx).window sl 0 1)).and
      ((hx i).window sl 1 2))

theorem key_tests (he : End p i B C) (P : Plan k) (K : ℝ) :
    Tests P K (key p i C) :=
  fun _ sl y ↦ key_test he (path_x P K _ y) (path_z P K _ y) sl (path_first sl P y)

theorem key_meas (he : End p i B C) (u : ℝ) : MeasurableSet (key p i C u) := by
  obtain ⟨η,hη⟩ := one_ray (show (0:ℝ) < 1 from one_pos)
  have h : Decided (fun _ ↦ (0 : Joint k)) (fun b ↦ (b.1,b.2) ∈ key p i C u) :=
    key_test he (fun m ↦ ⟨(measurable_pi_apply m).comp measurable_fst,const ..⟩)
      (fun m ↦ ⟨(measurable_pi_apply m).comp measurable_snd,const ..⟩)
      hη (scalar ..)
  exact h.meas

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
