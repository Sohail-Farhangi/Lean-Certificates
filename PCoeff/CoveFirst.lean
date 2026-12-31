module

public import PCoeff.CoveObstruct
public import PCoeff.BackPair

/-! # Recognizing the first letter from a small left flag -/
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


def First (W : List (Fin k)) (i : Fin k) := ∃ V, W = i::V

theorem Apart.first (h : Apart z τ) (hn : W.Nodup) (hl : W.length = k)
    (hi : i ∈ W) (hs : |position W z i| ≤ τ) : First W i := by
  obtain ⟨U,V,rfl⟩ := List.append_of_mem hi
  rw [suffix_position hn] at hs
  by_cases he : U = []
  · exact ⟨V,by simp [he]⟩
  exact (h U he (by simp at hl; omega)).not_ge hs |>.elim

theorem Apart.first_top (h : Apart z τ) (hp : p.Valid) (hc : z ∈ cone p)
    (hi : Suspend.up p z i ≤ τ) : First p.top i := by
  apply h.first hp.1 (full_len hp.1 fun m ↦ (hp.2.2 m).1) (hp.2.2 i).1
  change |Suspend.up p z i| ≤ τ
  rwa [abs_of_nonneg (hc.1 _)]

theorem Apart.first_bot (h : Apart z τ) (hp : p.Valid) (hc : z ∈ cone p)
    (hi : dn p z i ≤ τ) : First p.bottom i := by
  apply h.first hp.2.1 (full_len hp.2.1 fun m ↦ (hp.2.2 m).2) (hp.2.2 i).2
  rw [← abs_neg]
  change |dn p z i| ≤ τ
  rwa [abs_of_nonneg (hc.2 _)]

end Cove

end Sea
end Riding
end Defect
end PMix.Fixed
