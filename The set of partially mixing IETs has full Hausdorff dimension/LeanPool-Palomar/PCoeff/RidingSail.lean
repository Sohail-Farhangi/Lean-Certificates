module

public import PCoeff.RidingTravel

/-! # Finite horizontal itineraries -/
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


inductive Sail (p : Rows (Fin k)) (z : Fin k → ℝ) :
    Fin k → ℝ → List (Fin k) → Fin k → Prop
  | stay (i : Fin k) (r : ℝ) : Sail p z i r [] i
  | step {i j o : Fin k} {r : ℝ} {U : List (Fin k)} :
      Next p z i j r → Sail p z j (r - z i) U o → Sail p z i r (i :: U) o

def cell (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x z : Fin k → ℝ)
    (i : Fin k) (u r : ℝ) := P (L p x i+u) (L p z i+r)

omit [MeasurableSpace X] [MeasurableEq X]

theorem Sail.travel (Z : PMix.Zip.Chart H P d p x z)
    (hp : p.Valid) (hd : 0 < d) (hx : ∀ j, 0 < x j)
    (h : Sail p z i r U j) (hr : Here p z i r) (hu : u ∈ Ico 0 (x i))
    (hv : v ∈ Ico 0 (x j)) (he : u+s = spanLen U x + v) :
    Here p z j (r-spanLen U z) ∧
      H.move s (cell P p x z i u r) = cell P p x z j v (r-spanLen U z) := by
  induction h generalizing u s with
  | stay i r =>
    simp only [spanLen,List.map_nil,List.sum_nil,zero_add] at he
    simp only [spanLen,List.map_nil,List.sum_nil,sub_zero]
    subst v
    exact ⟨hr,Z.along i _ _ _ hu hv hr⟩
  | @step i j o r U hn _ ih =>
    obtain ⟨hr',he'⟩ := hn.travel Z hp hd hx hr
    have h' : 0 + (u+s-x i) = spanLen U x + v := by
      have hx' : spanLen (i::U) x = x i + spanLen U x := by simp [spanLen]
      linarith
    have hz : r-spanLen (i::U) z = r-z i-spanLen U z := by
      simp [spanLen,sub_sub]
    rw [hz]
    obtain ⟨ha,hb⟩ := ih hr' ⟨le_rfl,hx _⟩ hv h'
    refine ⟨ha,?_⟩
    unfold cell at hb ⊢
    rw [he'.follow Z hu hr]
    rw [add_zero] at hb
    exact hb

end Riding

end Defect

end PMix.Fixed
