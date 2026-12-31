module

public import PCoeff.PathFaults

/-! # Endpoint checks imply commutation for an arbitrary elapsed time -/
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


namespace PathCost
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}


theorem clear_path (ha : q ∉ failed W s t N)
    (hb : W.V.move r q ∉ failed W s t N) :
    q ∉ Beam.spoiled W s r N := by
  have h (m : ℕ) (hm : m ≤ N) :
      W.V.move r (W.H.move (m*s) q) = W.H.move (m*s) (W.V.move r q) := by
    induction m with
    | zero => simp [W.H.zero]
    | succ m ih =>
      have he : W.H.move s (W.H.move (m*s) q) = W.V.move t (W.H.move (m*s) q) :=
        not_not.mp (fun h ↦ ha (mem_iUnion₂.mpr ⟨m,Finset.mem_range.mpr hm,h⟩))
      have he' : W.H.move s (W.H.move (m*s) (W.V.move r q)) =
          W.V.move t (W.H.move (m*s) (W.V.move r q)) :=
        not_not.mp (fun h ↦ hb (mem_iUnion₂.mpr ⟨m,Finset.mem_range.mpr hm,h⟩))
      rw [Nat.cast_succ,add_mul,one_mul,W.H.add,W.H.add,he,he',← ih (by omega),
        ← W.V.add,← W.V.add,add_comm t]
  intro hv
  obtain ⟨j,hj,h₁⟩ := mem_iUnion₂.mp hv
  have h₂ := h (j+1) (Finset.mem_range.mp hj)
  rw [Nat.cast_succ,add_mul,one_mul,W.H.add,W.H.add,← h j (Finset.mem_range.mp hj).le] at h₂
  exact h₁ h₂

theorem follow (ha : q ∉ faults W s t N)
    (hb : W.V.move r q ∉ faults W s t N) :
    q ∉ Beam.lapse W |s| r N := by
  have hh := clear_path (not_or.mp ha).1 (not_or.mp hb).1
  have hh' := clear_path (not_or.mp ha).2 (not_or.mp hb).2
  unfold Beam.lapse
  rcases le_total 0 s with hs|hs
  · rw [abs_of_nonneg hs]; exact not_or.mpr ⟨hh,hh'⟩
  rw [abs_of_nonpos hs,neg_neg]; exact not_or.mpr ⟨hh',hh⟩

end PathCost
end Riding
end Defect
end PMix.Fixed
