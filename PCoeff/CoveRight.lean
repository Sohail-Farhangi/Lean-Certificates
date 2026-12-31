module

public import PCoeff.CoveFirst

/-! # All upper right corners are separated, and the lower terminal is the only overhang -/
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


open RankBand.Tide.Back

theorem Apart.right (h : Apart z τ) (hp : p.Valid) (hc : z ∈ cone p)
    (h₀ : 0 ≤ ∑ m, z m) (i : Fin k) : τ < corner p z i := by
  obtain ⟨U,V,he⟩ := List.append_of_mem (hp.2.2 i).1
  have ht := full_top hp hc h₀
  have hn := hp.1
  have hl := full_len hp.1 (fun m ↦ (hp.2.2 m).1)
  rw [he] at ht hn hl
  have hg := ht.drop.head
  rw [zero_add] at hg
  have hh := h (U++[i]) (by simp) (by simp at hl ⊢; omega)
  rw [spanLen_append,show spanLen [i] z = z i by simp [spanLen],abs_of_nonneg hg] at hh
  rw [corner,Suspend.up,he,suffix_position hn]
  exact hh

theorem Apart.inner (h : Apart z τ) (hp : p.Valid) (hc : z ∈ cone p)
    (h₀ : 0 ≤ ∑ m, z m) (hτ : 0 ≤ τ) (hi : ¬ Terminal p.bottom i) :
    regular p z i := by
  refine ⟨hτ.trans_lt (h.right hp hc h₀ i),?_⟩
  obtain ⟨U,V,he⟩ := List.append_of_mem (hp.2.2 i).2
  cases V with
  | nil => exact (hi ⟨_,he⟩).elim
  | cons m V =>
    have hn := hp.2.1
    have hl := full_len hp.2.1 (fun m ↦ (hp.2.2 m).2)
    have hg : 0 ≤ -position p.bottom z m := hc.2 m
    rw [he] at hn hl hg
    have he' := nextOf hn z
    rw [he',suffix_position hn] at hg
    have hh := h (U++[i]) (by simp) (by simp at hl ⊢; omega)
    rw [spanLen_append,show spanLen [i] z = z i by simp [spanLen],
      abs_of_nonpos (neg_nonneg.mp hg)] at hh
    rw [corner,height_eq,dn,he,suffix_position hn]
    linarith

end Cove

end Sea
end Riding
end Defect
end PMix.Fixed
