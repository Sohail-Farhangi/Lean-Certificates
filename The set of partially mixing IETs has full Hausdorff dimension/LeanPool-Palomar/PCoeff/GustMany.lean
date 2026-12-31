module

public import PCoeff.GustLanes

/-! # A lane of width one jump is tested on every whole repeat -/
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


namespace Gust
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


theorem many (Z : Floor W p x z d P)
    (ha : N*|s| ≤ a) (hb : a+M₁*|p.jump x i|+N*|s| ≤ x i) (t : ℝ)
    (hm : Measurable (Function.uncurry P)) :
    copies (lanes W P p x i s t a N) |p.jump x i| M₁ ×ˢ Ico 0 (height p z i) ⊆
      (Defect.cell Z hm i).pull (PathCost.faults W s t N) := by
  rintro ⟨w,b⟩ ⟨hw,hy⟩
  obtain ⟨m,hm',hu⟩ := mem_iUnion₂.mp hw
  have hm'' := Finset.mem_range.mp hm'
  let u := w + -((m:ℝ)*|p.jump x i|)
  change u ∈ lanes W P p x i s t a N at hu
  have hv : w = u + m*|p.jump x i| := by unfold u; ring
  have hu' : room (x i) (N*|s|) u := by
    simpa using copies_room (abs_nonneg _) ha hb hu.1 (show 0 < M₁ by omega)
  have hw' := copies_room (abs_nonneg _) ha hb hu.1 hm''
  rw [← hv] at hw'
  obtain ⟨n,hn⟩ := at_jump m (p.jump x i)
  refine ⟨⟨hw'.mem (by positivity),hy⟩,?_⟩
  exact (faults_iff Z hu' hw' ⟨le_rfl,Z.high i⟩ hy (n₂:=n) (by rwa [← hn])).mp hu.2

end Gust
end Riding
end Defect
end PMix.Fixed
