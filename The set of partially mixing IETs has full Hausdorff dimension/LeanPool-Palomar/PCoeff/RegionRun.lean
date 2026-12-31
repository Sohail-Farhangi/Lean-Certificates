module

public import PCoeff.RegionRatio
public import PMix.Ends

/-! # Forced end labels occur along just one run -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Region
variable {D H B₀ Q : ℝ}


open Prism

theorem keeps (h : Walk p l r) (he : Ends p w i) (hn : ∀ e ∈ l, e.loser ≠ w) :
    ∀ e ∈ l, e.winner = w := by
  induction h generalizing i with
  | nil => simp
  | @cons p q r e l h₁ h₂ ih =>
    have he' : e.winner = w := by
      rcases h₁.ends.eq_or_swap he with h|h
      · exact h.1
      exact (hn _ List.mem_cons_self h.2).elim
    obtain ⟨j,_,hj⟩ := h₁.carries
    rw [he'] at hj
    intro o ho
    rcases List.mem_cons.mp ho with rfl|ho
    · exact he'
    exact ih hj (fun a ha ↦ hn a (List.mem_cons_of_mem _ ha)) o ho

theorem one_run {g : Fin k → ℝ} (h : Walk p l r) (hp : p.Valid)
    (hs : Simple p) (ht : Ends p w j)
    (hz : ∀ i, 0 < height p z i) (ha : multiple p (product ℝ l *ᵥ g) w)
    (hb : multiple r g i) : i = w ∧ ∀ e ∈ l, e.winner = w := by
  have he : ∃ A, p.top = A ++ [w] ∨ p.bottom = A ++ [w] := by
    obtain ⟨s,A,B,h'⟩ := ht
    cases s
    · exact ⟨A,Or.inl (by rw [h']; rfl)⟩
    exact ⟨A,Or.inr (by rw [h']; rfl)⟩
  obtain ⟨A,hA⟩ := he
  obtain ⟨hi,hl⟩ := unbroken h hp hs hA hz ha hb
  exact ⟨hi,keeps h ht hl⟩

end Region

end Traverse
end PMix.Fixed
