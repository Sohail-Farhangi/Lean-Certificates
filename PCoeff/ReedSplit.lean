module

public import PCoeff.ReedOther
public import PCoeff.TourExpose

/-! # Rotating exactly the suffix that distinguishes two bottom labels -/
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


namespace Reed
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

open Gust Meter
variable {s₂ t₂ t₁ : ℝ} {j₁ : ℤ}

open Chime Mosaic
variable {m₂ m₃ : ℤ}


theorem split (h : Rail p i) (hx : ∀ i, 0 < x i) (hj : j ≠ i)
    (hl : R p x l < R p x j) :
    ∃ (q : Rows (Fin k)) (D : List (Fin k)), Walk p (arrows .top i D.reverse) q ∧
      D.Nodup ∧ i ∉ D ∧ j ∈ D ∧ l ∉ D := by
  obtain ⟨A,hT⟩ := h.top
  obtain ⟨D,hB⟩ := h.bottom
  have hm := (h.ok.2.2 j).2
  rw [hB] at hm
  obtain ⟨U,V,rfl⟩ := List.append_of_mem ((List.mem_cons.mp hm).resolve_left hj)
  have hd := h.ok.2.1
  have he : p.bottom = (i::U)++j::V := hB
  rw [he] at hd
  have hi : i ∉ j::V := fun hu ↦ hd.disjoint List.mem_cons_self hu
  have hn : i ∉ U := (List.nodup_cons.mp (List.nodup_append'.mp hd).1).1
  have ha : p = orient .top (A++[i]) (i::(U++j::V)) := by
    cases p; exact congrArg₂ Rows.mk hT hB
  refine ⟨orient .top (A++[i]) (i::((j::V)++U)),j::V,?_,
    (List.nodup_append'.mp hd).2.1,hi,List.mem_cons_self,?_⟩
  · rw [ha]
    simpa only [List.nil_append,List.reverse_reverse] using
      walk_run .top i A [] U (j::V).reverse (by simp) hn (by simpa only [List.mem_reverse] using hi)
  intro hl'
  have hu : l ∉ (i::U) := fun hm ↦ hd.disjoint hm hl'
  have hj' : j ∉ (i::U) := fun hm ↦ hd.disjoint hm List.mem_cons_self
  unfold R at hl
  rw [he,position_at _ _ hj',position_out _ _ hu] at hl
  exact hl.not_ge (le_add_of_nonneg_right (position_nonneg _ _ hx))

end Reed
end Riding
end Defect
end PMix.Fixed
