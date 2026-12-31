module

public import PCoeff.PlantCode

/-! # Construction of the lower-bound model from simultaneous tests -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open Radial.Plant Radial.Site Radial.Charts
variable {ι : Type} [Fintype ι] {p₀ ε : ℝ} (F : Free (gauge C M) p₀ ι)
  (S : ℕ → Option (Bundle (Gaps r A J))) {E : List ι → ℕ → List ι → Prop}


theorem model_of_tests {W B : ℝ} {s : Set (Space k)}
    (T : Radial.Charts.Schedule (charts C M hs hc) (sites F S) p₀ ε W B)
    (h : PMix.Window.RareTest F.P E) (he : 0 < ε)
    (hX : ∀ ω, PMix.Window.Avoids E ω → output C M F S ω ∈ s) :
    Nonempty (Model (charts C M hs hc) p₀ ε s) := by
  let _ : MeasurableSpace ι := ⊤
  let _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  obtain ⟨ν,g,hν,hg,ha,hp⟩ := clean_paid F S h he
  refine ⟨{ S := sites F S, W := W, B := B, R := T, paths := ℕ → ι,
            ν := ν, X := output C M F S ∘ g, z := choices F S ∘ g,
            law := ⟨(output_meas C M F S).comp hg,?_,hp⟩, outcome := fun ω ↦ hX _ (ha ω) }⟩
  exact fun ω n ↦ output_tile C M F S (g ω) n

end Return

end PMix.Fixed
