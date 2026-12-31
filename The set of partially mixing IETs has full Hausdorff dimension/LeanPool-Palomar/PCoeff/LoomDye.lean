module

public import PCoeff.Loom

/-! # Realizing a color word as a coloring of the visits -/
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

variable {v : Fin k → ℝ}

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}

open Rank
variable {α : Type} [Fintype α] {Y Z : α → ℝ} {F' : α → Fin k} {K : Fin k → List α} {m n : ℕ}


omit [Fintype α] in
theorem paint_list {L : List α} {B : List Bool} (h : L.length = B.length)
    (hn : L.Nodup) : ∃ c : α → Bool, L.map c = B := by
  induction L generalizing B with
  | nil => exact ⟨fun _ ↦ false,by symm; simpa using h.symm⟩
  | cons a L ih =>
    cases B with
    | nil => simp at h
    | cons b B =>
      obtain ⟨hn,hu⟩ := List.nodup_cons.mp hn
      obtain ⟨c,hc⟩ := ih (B:=B) (by simpa using h) hu
      refine ⟨Function.update c a b,?_⟩
      rw [List.map_cons,Function.update_self,← hc]
      congr 1
      exact List.map_inj_left.mpr fun i hi ↦ Function.update_of_ne (show i ≠ a from fun e ↦ hn (e ▸ hi)) _ _

theorem dye (h : ∀ i, (samples F' Y i).length = (C i).length) :
    ∃ c : α → Bool, ∀ i, (samples F' Y i).map c = C i := by
  choose b hb using fun i ↦ paint_list (h i) (samples_once _ _ _)
  refine ⟨fun a ↦ b (F' a) a,fun i ↦ ?_⟩
  rw [← hb i]
  exact List.map_inj_left.mpr fun a ha ↦ by rw [samples_mem.mp ha]

end Thread

end Hinge

end Prism
end PMix.Fixed
