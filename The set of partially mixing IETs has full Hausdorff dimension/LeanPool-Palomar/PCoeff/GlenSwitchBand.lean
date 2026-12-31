module

public import PCoeff.GlenExtract

/-! # A switch along a band of initial offsets -/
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


namespace Glen
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ} {M₀ : List (Arrow (Fin k))}

open Windward Gust
variable {n₂ : ℤ} {ε : ℝ}


theorem switch_band (hp : p.Valid) (h : Walk p M₀ r₀) (hw : Widths M₀ x a₀)
    (hx : ∀ i, 0 < a₀ i) (hi : l ∉ itinerary M₀ i) (hs : Switch M₀ l i U)
    (hF : MeasurableSet F) (hf : ∀ a ∈ F, ∃ b, follows r₀ a₀ U a b) :
    ∃ G, volume.real F = volume.real G ∧ Band p x l r₀ a₀ i G := by
  obtain ⟨B,C,rfl,hB,hC⟩ := hs
  obtain ⟨m,hm,hl⟩ := List.mem_flatMap.mp hB
  have hm' : m ≠ i := by rintro rfl; exact hi hl
  obtain ⟨U,V,rfl⟩ := List.append_of_mem hm
  rw [List.append_assoc,List.cons_append] at hf
  have hv : l ∈ unfoldPath M₀ (U++[m]) :=
    List.mem_flatMap.mpr ⟨m,by simp,hl⟩
  obtain ⟨D,o,E,hE,ho,hD⟩ := adjacent hm' hv
    (show i ∈ V++C from List.mem_append.mpr (Or.inr hC))
  rw [hE] at hf
  let c := L r₀ a₀ i - r₀.jump a₀ ⬝ᵥ vector (D++[o])
  let G := (· + c) ⁻¹' F
  have ha : ∀ v ∈ G, v ∈ Ico 0 (a₀ i) ∧
      ∃ a, follows r₀ a₀ (D++[o]) a (L r₀ a₀ i+v) := by
    intro v hvg
    obtain ⟨b,hb⟩ := hf (v+c) hvg
    obtain ⟨a,ha,hh⟩ := Traverse.cut_word hb
    have he : a = L r₀ a₀ i+v := by rw [Edge.endpoint (h.valid hp) hx ha]; unfold c; ring
    rw [he] at ha hh
    rw [follows] at hh
    have h₀ : L r₀ a₀ i+v ∈ Ico (L r₀ a₀ i) (L r₀ a₀ i+a₀ i) := hh.1
    exact ⟨⟨by linarith only [h₀.1],by linarith only [h₀.2]⟩,_,ha⟩
  refine ⟨G,?_,landing hp h hw hx ho hD (hF.preimage (measurable_id'.add_const _))
    (fun _ hv ↦ (ha _ hv).1) (fun _ hv ↦ (ha _ hv).2)⟩
  simp only [G,measureReal_def,measure_preimage_add_right]

end Glen
end Riding
end Defect
end PMix.Fixed
