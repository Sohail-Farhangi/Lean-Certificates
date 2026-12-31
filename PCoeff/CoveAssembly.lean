module

public import PCoeff.CoveOrigins

/-! # Assembling the word decomposition from the three boundary labels -/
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


theorem First.notLast (hi : First W i) (hn : W.Nodup) (hm : j ∈ W)
    (hne : i ≠ j) : ¬ Terminal W i := by
  obtain ⟨V,rfl⟩ := hi
  rintro ⟨U,he⟩
  cases U with
  | nil =>
    rw [he] at hm
    exact hne (by symm; simpa using hm)
  | cons m U =>
    have hv := (List.cons.inj he).2
    have ht := (List.nodup_cons.mp hn).1
    exact ht (by rw [hv]; simp)

theorem rails (hp : p.Valid) (hi : First p.bottom i) (hj : First p.top j)
    (ht : Terminal p.bottom j) (hne : i ≠ j) : ∃ U V B, Rails p i j U V B := by
  obtain ⟨W,hw⟩ := hj
  have hm := (hp.2.2 i).1
  rw [hw] at hm
  obtain ⟨U,V,rfl⟩ := List.append_of_mem ((List.mem_cons.mp hm).resolve_left hne)
  obtain ⟨B,hB⟩ := ht
  obtain ⟨C,hC⟩ := hi
  rw [hC] at hB
  cases B with
  | nil => exact (hne (List.cons.inj hB).1).elim
  | cons m B =>
    obtain rfl := (List.cons.inj hB).1
    exact ⟨U,V,B,⟨hp,hw,hC.trans hB⟩⟩

end Cove

end Sea
end Riding
end Defect
end PMix.Fixed
