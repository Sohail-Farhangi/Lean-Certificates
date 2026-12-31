module

public import PCoeff.GlenWord

/-! # Decomposing an arriving band into its paid and exceptional parts -/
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


theorem split (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hl : l ∈ U) (hG : MeasurableSet G) (hf : volume G ≠ ∞)
    (hF : MeasurableSet F) (hh : F ⊆ Ico 0 b)
    (h : ∀ v ∈ F, ∃ a, follows p x U a (c+v)) :
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ F ∧ volume.real F ≤ volume.real G+volume.real E ∧
      ∀ v ∈ E, Access p x l G (c+v) := by
  obtain ⟨r,hr⟩ := one_word (G:=G) hp hx hl
  let D := (· + (c+r)) ⁻¹' G
  have he : volume D = volume G := measure_preimage_add_right ..
  have hf' : volume (F \ D) ≠ ∞ :=
    measure_ne_top_of_subset (sdiff_subset.trans hh) measure_Ico_lt_top.ne
  refine ⟨F \ D,hF.diff (hG.preimage (measurable_id'.add_const _)),sdiff_subset,?_,?_⟩
  · have hs : F ⊆ D ∪ (F \ D) := by
      intro v hv
      by_cases hv' : v ∈ D
      · exact Or.inl hv'
      exact Or.inr ⟨hv,hv'⟩
    have hb : volume D ≠ ∞ := he ▸ hf
    refine (measureReal_mono hs (measure_union_lt_top hb.lt_top hf'.lt_top).ne).trans
      ((measureReal_union_le ..).trans_eq ?_)
    rw [measureReal_def,he]; rfl
  rintro v ⟨hv,hv'⟩
  obtain ⟨a,ha⟩ := h v hv
  apply hr a _ ha
  rw [show c+v+r = v+(c+r) by ring]
  exact hv'

end Glen
end Riding
end Defect
end PMix.Fixed
