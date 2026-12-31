module

public import PCoeff.DuneMiddle

/-! # The cost of rejected base points from all levels of a column -/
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


namespace Dune
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter

open Patrol Matrix
variable {J : List (Arrow (Fin k))}

open Glen

variable {q₁ q₂ q₃ q₄ : X} {γ : Bool} {d₀ : ℝ}

variable {j₁ j₂ : ℤ} {s₂ t₁ t₂ : ℝ}

open Traverse.Bank Chime

open Prism.Hinge.Strand.Gate.Bay
variable {a₁ a₂ δ : ℝ} {j₃ j₄ : ℤ}

open Ferry
variable {a₃ a₄ : ℝ} {n₁ n₂ n₃ : ℕ}

variable {S D I B₀ : Set ℝ} {L₀ : List (Fin k)}

variable {T Y : ℝ → ℝ}

open Firth
variable {E : Set ℝ} {s₃ c₃ a₅ : ℝ}

open Strait Alto Prism.Shape Return Thread Mosaic
variable {r₁ : Rows (Fin k)} {M₃ : List (Arrow (Fin k))}

open Ria Fjord

open Weir
variable {ε : ℝ}


def openBases (W : Axes μ) (P : ℝ → ℝ → X) (s t : ℝ) (N : ℕ) : Set ℝ :=
  (fun a ↦ P a 0) ⁻¹' (PathCost.faults W s t N)ᶜ

include hm in
theorem open_meas (W : Axes μ) (s t : ℝ) (N : ℕ) :
    MeasurableSet (openBases W P s t N) :=
  (PathCost.measurable_faults ..).compl.preimage (hm.comp (measurable_id'.prodMk measurable_const))

theorem room_of_mem (ha : a ∈ middle b M ε) :
    room M (2*ε) (a-b) := by
  constructor <;> linarith only [ha.1,ha.2]

theorem marked (Z : Floor W p x z d P)
    (hA : Calibrated Z hm K) (hK : 0 ≤ K) (l : Fin k) (s t : ℝ) (N : ℕ) :
    share (openBases W P s t N)ᶜ (middle (L p x l) (x l) (N*|s|)) * height p z l ≤
      K*(2*N*error W s t) := by
  let B := (openBases W P s t N)ᶜ ∩ middle (L p x l) (x l) (N*|s|)
  let F := (· + L p x l) ⁻¹' B
  have he : volume.real F = volume.real B :=
    (measurePreserving_add_right volume (L p x l)).measureReal_preimage
      ((open_meas (hm:=hm) W s t N).compl.inter measurableSet_Ico).nullMeasurableSet
  have h : F ×ˢ Ico 0 (height p z l) ⊆
      (Defect.cell Z hm l).pull (PathCost.faults W s t N) := by
    rintro ⟨u,y⟩ ⟨hu,hy⟩
    change u+L p x l ∈ B at hu
    rw [add_comm] at hu
    have hr : room (x l) (N*|s|) u := by
      have hn : 0 ≤ (N:ℝ)*|s| := by positivity
      constructor <;> linarith only [hu.2.1,hu.2.2,hn]
    refine ⟨⟨hr.mem (by positivity),hy⟩,?_⟩
    exact (Gust.faults_iff Z hr hr ⟨le_rfl,Z.high l⟩ hy (n₂:=0) (by simp)).mp
      (not_not.mp hu.1)
  have hh := measureReal_mono (μ:=volume) h
    (measure_ne_top_of_subset inter_subset_left (Defect.cell Z hm l).finite_pane)
  rw [Measure.volume_eq_prod,measureReal_prod_prod,he,show volume.real (Ico 0 (height p z l)) =
    height p z l by simp [measureReal_def,Real.volume_Ico,(Z.high l).le]] at hh
  exact hh.trans ((hA.dominated le_rfl l _ (PathCost.measurable_faults ..)).trans
    (mul_le_mul_of_nonneg_left (PathCost.faults_le ..) hK))

end Dune
end Riding
end Defect
end PMix.Fixed
