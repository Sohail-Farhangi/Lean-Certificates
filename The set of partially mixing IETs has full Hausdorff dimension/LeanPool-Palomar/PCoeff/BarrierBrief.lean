module

public import PCoeff.BarrierLength
public import PCoeff.BarrierFormula

/-! # A finite set of admissible word lengths suffices -/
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

omit [MeasurableEq X] [IsFiniteMeasure μ]

namespace Barrier
open Prism.Shape
variable {l h : Fin k}

open Stamp Stamp.Pane
variable {I J : Set (ℝ × ℝ)}


theorem bound_cross (hp : p.Valid) (i j l : Fin k) : crossVector p i j l ≤ 1 := by
  rw [crossVector,Pi.sub_apply]
  exact (sub_le_self _ (counts_nn _ _)).trans
    (bound_prior hp.2.1 (fun a ↦ (hp.2.2 a).2) j l)

theorem deep_length (hI : End p i B C) (he : vector U = vector C) : U.length ≤ k := by
  have hs := congrArg (fun v : Fin k → ℝ ↦ ∑ l, v l) he
  simp only [Ink.total,Nat.cast_inj] at hs
  rw [hs]
  have hn := hI.valid.2.1
  rw [hI.bottom] at hn
  have hc := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).2
  simpa using hc.length_le_card

def brief (p : Rows (Fin k)) (z : Fin k → ℝ) (i : Fin k) (r : ℝ) (j : Fin k)
    (v : Fin k → ℝ) :=
  ∃ U : List (Fin k), U.length ≤ k ∧ Sail p z i r U j ∧ vector U = v

theorem reduce (hf : ∀ U, vector U = f → U.length ≤ k) :
    (∃ U, Sail p z i r U j ∧ vector U = f) ↔ brief p z i r j f :=
  ⟨fun ⟨U,h,e⟩ ↦ ⟨U,hf _ e,h,e⟩,fun ⟨U,_,h,e⟩ ↦ ⟨U,h,e⟩⟩

theorem bot_brief (hI : End p i B C) :
    Bot p z i j C y ↔
      if 0 ≤ y + height p z i then
        brief p z i (y-R p z i) j (crossVector p i j)
      else brief p z j (y+height p z i-R p z j) j (vector C) := by
  unfold Bot
  split
  · exact reduce (fun _ e ↦ short_vector e (bound_cross hI.valid i j))
  exact reduce (fun _ e ↦ deep_length hI e)

end Barrier

end Riding

end Defect

end PMix.Fixed
