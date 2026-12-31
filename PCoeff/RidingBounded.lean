module

public import PCoeff.RidingSail

/-! # Every finite horizontal distance is realized -/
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


omit [MeasurableSpace X] [MeasurableEq X]

theorem sail_bounded (Z : PMix.Zip.Chart H P d p x z) (hp : p.Valid)
    (hd : 0 < d) (hs : 0 ≤ ∑ i, z i) (ha : 0 < a) (hx : ∀ j, a ≤ x j)
    (hr : Here p z i r) (ht : 0 ≤ t)
    {n : ℕ} (hn : t < n*a) :
    ∃ U j v, Sail p z i r U j ∧ v ∈ Ico 0 (x j) ∧ t = spanLen U x + v := by
  induction n generalizing i r t with
  | zero => simp at hn; exact (hn.not_ge ht).elim
  | succ n ih =>
    rcases lt_or_ge t (x i) with h|h
    · exact ⟨[],i,t,.stay _ _,⟨ht,h⟩,by simp [spanLen]⟩
    have hz (j) : 0 < height p z j := by rw [height_roof]; exact Z.pos _
    obtain ⟨j,hj⟩ := next_exists hp hs hz hr
    have hr' := (hj.travel Z hp hd (fun l ↦ ha.trans_le (hx l)) hr).1
    have h' : t-x i < n*a := by push_cast at hn; linarith only [hn,hx i]
    obtain ⟨U,o,v,hU,hv,he⟩ := ih hr' (sub_nonneg.mpr h) h'
    refine ⟨i::U,o,v,.step hj hU,hv,?_⟩
    have hx' : spanLen (i::U) x = x i + spanLen U x := by simp [spanLen]
    linarith

end Riding

end Defect

end PMix.Fixed
