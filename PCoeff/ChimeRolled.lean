module

public import PCoeff.ChimeUnique
public import PCoeff.ChimeEntry
public import PCoeff.ChimeWrap

/-! # Wrapping an arbitrary vertical link into a prescribed strip -/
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


namespace Chime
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


theorem Run.roll (Z : Floor W p x z d P) (hu : u ∈ Ico 0 (x i))
    (hv : v ∈ Ico 0 (x i)) (he : v = u+j₁*p.jump x i) (β : Bool) :
    Run W P p x i β u v (j₁*height p z i) 0 := by
  subst v
  refine ⟨signed_roll Z hu hv 0,?_⟩
  rw [add_sub_cancel_left]
  exact signedTurns Z i β j₁

theorem Run.wrap (h : Run W P p x i β u v t c)
    (Z : Floor W p x z d P) (hx : Independent x)
    (hg : |p.jump x i| ≤ x i) (hg' : 0 < |p.jump x i|)
    (hp : Keel.Facing β (L p x i) (R p x i))
    (hv : v ∈ Ico 0 (x i)) (hw : w₁ ∈ Ico 0 (x i))
    (h' : Run W P p x i β u w₁ r c) :
    ∃ j : ℤ, v-w₁ = j*p.jump x i := by
  obtain ⟨l,hl,j,hj⟩ := Chime.wrap hg' 0 0 w₁
  rw [zero_add] at hj hl
  have hl' : l ∈ Ico 0 (x i) := ⟨hl.1,hl.2.trans_le hg⟩
  have H := h'.join (Run.roll Z hw hl' (by linarith only [hj] : l = w₁+j*p.jump x i) β)
  rw [add_zero] at H
  obtain ⟨m,hm,n,hn⟩ := Chime.wrap hg' 0 0 v
  rw [zero_add] at hn hm
  have hm' : m ∈ Ico 0 (x i) := ⟨hm.1,hm.2.trans_le hg⟩
  have H' := h.join (Run.roll Z hv hm' (by linarith only [hn] : m = v+n*p.jump x i) β)
  rw [add_zero] at H'
  rw [← zero_add |p.jump x i|] at hl hm
  have he := (H.unique Z hx hg hp hl' hm' hl hm H').1
  exact ⟨j-n,by rw [Int.cast_sub,sub_mul]; linarith only [hj,hn,he]⟩

end Chime
end Riding
end Defect
end PMix.Fixed
