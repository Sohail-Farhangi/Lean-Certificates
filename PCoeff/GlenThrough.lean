module

public import PCoeff.WindPair
public import PCoeff.GustSpan
public import PCoeff.SprayMidpoint
public import PCoeff.TroveAvoid

/-! # Zero entrance count on a word following a last visit -/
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


theorem leave (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hg : |p.jump x l| ≤ x l)
    (hf : Keel.Facing β (L p x l) (R p x l)) (hj : j ≠ l)
    (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x j))
    (he : p.iet x (L p x i+u) = L p x j+v) :
    Count x l β i j (v-u) 0 := by
  rw [hp.iet_apply hx (cell_piece hu)] at he
  have h := PathCost.crossing hp hx hg hf hu hv (by unfold L at he; unfold R L; linarith only [he])
  simpa only [enter,hj,and_false,ite_false] using h

theorem through (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hg : |p.jump x l| ≤ x l)
    (hf : Keel.Facing β (L p x l) (R p x l)) (hj : j ≠ l)
    (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x j))
    (h : follows p x (i::U) (L p x i+u) (L p x j+v))
    (hU : l ∉ U) : Count x l β i j (v-u) 0 := by
  induction U generalizing i u with
  | nil =>
    rw [follows,follows] at h
    exact Glen.leave hp hx hg hf hj hu hv h.2
  | cons m U ih =>
    rw [follows] at h
    let w := p.iet x (L p x i+u)-L p x m
    have he : p.iet x (L p x i+u) = L p x m + w := by unfold w; ring
    have h₀ := h.2
    rw [he] at h₀
    have hw : w ∈ Ico 0 (x m) := by
      rw [follows] at h₀
      have hh : L p x m+w ∈ Ico (L p x m) (L p x m+x m) := h₀.1
      exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
    have h₁ := Glen.leave hp hx hg hf (show m ≠ l by rintro rfl; exact hU List.mem_cons_self) hu hw he
    have h₂ := ih hw h₀ (fun h' ↦ hU (List.mem_cons_of_mem _ h'))
    simpa only [show w-u+(v-w) = v-u by ring,zero_add] using h₁.join h₂

end Glen
end Riding
end Defect
end PMix.Fixed
