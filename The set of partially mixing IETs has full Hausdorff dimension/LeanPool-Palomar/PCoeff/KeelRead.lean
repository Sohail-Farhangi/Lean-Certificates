module

public import PCoeff.KeelCross

/-! # A horizontal displacement formula with one prohibited letter -/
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


namespace Keel
variable {l : Fin k} {N : ℕ}


omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem read (Z : Floor W p x z d P) (hd : 0 < d) (hx : ∀ j, a ≤ x j)
    (hr : Here p z i r) (ht : Here p z j t) (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x j))
    (he : W.H.move s (cell P p x z i u r) = cell P p x z j v t)
    (hl : 0 ≤ u+s) (hn : u+s < N*a)
    (hi : i ≠ l ∨ u+s < x i) (hs : s ≤ x l) :
    ∃ U, l ∉ U ∧ u+s = spanLen U x + v := by
  induction N generalizing i r u s with
  | zero => simp at hn; exact (hn.not_ge hl).elim
  | succ N ih =>
    rcases lt_or_ge (u+s) (x i) with h|h
    · have he' : cell P p x z i (u+s) r = cell P p x z j v t := by
        unfold cell at he ⊢
        rw [← he,Z.along i _ _ _ hu ⟨hl,h⟩ hr]
      exact ⟨[],by simp,by simpa [spanLen] using (unique Z ⟨hl,h⟩ hv hr ht he').2.1⟩

    obtain ⟨o,ho,hq⟩ := crossing Z.toChart Z.valid hd Z.widths hr
    have hb : u+s-x i < x l := by linarith only [hu.2,hs]
    have he' : W.H.move (u+s-x i) (cell P p x z o 0 (r-z i)) = cell P p x z j v t := by
      unfold cell at he ⊢
      rw [hq.follow Z.toChart hu hr] at he
      rwa [add_zero]
    have h' : 0 + (u+s-x i) < N*a := by push_cast at hn; linarith only [hn,hx i]
    have hi' : o ≠ l ∨ 0 + (u+s-x i) < x o := or_iff_not_imp_left.mpr fun hh ↦ by
      rw [not_not.mp hh,zero_add]; exact hb
    obtain ⟨U,hU,h₁⟩ := ih ho ⟨le_rfl,Z.widths o⟩ he'
      (by rw [zero_add]; exact sub_nonneg.mpr h) h' hi' hb.le
    exact ⟨i::U,by simp [(hi.resolve_right h.not_gt).symm,hU],by
      rw [show spanLen (i::U) x = x i + spanLen U x by simp [spanLen]]
      linarith only [h₁]⟩

end Keel
end Riding
end Defect
end PMix.Fixed
