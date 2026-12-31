module

public import PCoeff.StrandRear
public import PCoeff.GleamLast
public import PCoeff.RegionRun

/-! # An initially terminal interval larger than every competitor can only win -/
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

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}


theorem no_loss_above (h : Walk p l q) (hw : Widths l x X)
    (hh : ∀ m, m ≠ w → x m < X w) : ∀ e ∈ l, e.loser ≠ w := by
  induction h generalizing x with
  | nil => simp
  | @cons p r q e l he h ih =>
    obtain ⟨y,hy,h₀⟩ := hw
    have hf : Widths [e] x y := ⟨y,hy,(he.width_iff.mp hy).1,rfl⟩
    rintro f hf'
    rcases List.mem_cons.mp hf' with hfg|h'

    · subst f
      intro hf'
      have hm := hh e.winner (by rw [← hf']; exact he.1)
      rw [← hf'] at hm
      exact hm.not_ge ((Edge.width_mono h₀ _).trans ((Edge.width_mono hf _).trans hy.2.1.le))
    exact ih h₀ (fun m hm ↦ (Edge.width_mono hf _).trans_lt (hh m hm)) f h'

theorem must_shrink (h : Walk p l q) (hw : Widths l x X)
    (he : Ends p w i) (hi : Initial l m) (hl : l ≠ []) :
    ∃ o, o ≠ w ∧ X m ≤ x o := by
  by_contra! hn
  have hm : m = w := by
    by_contra hh
    exact (hn m hh).not_ge (Edge.width_mono hw m)
  subst m
  have hh := keeps h he (no_loss_above h hw hn)
  obtain ⟨M,e,hM⟩ : ∃ M e, l = M ++ [e] := by
    clear hh h hw hn hi
    induction l using List.reverseRecOn with
    | nil => contradiction
    | append_singleton M e _ => exact ⟨M,e,rfl⟩
  exact hi M e hM (hh e (by rw [hM]; simp))

end Strand

end Hinge

end Prism
end PMix.Fixed
