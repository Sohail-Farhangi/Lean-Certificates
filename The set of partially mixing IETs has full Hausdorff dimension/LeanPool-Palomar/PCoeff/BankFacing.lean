module

public import PCoeff.BankStop

/-! # Suffix geometry at a winning end -/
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

namespace Bank
open Prism Region
variable {D T K E R : ℝ} {h g : Fin k → ℝ}


def facing (p : Rows (Fin k)) (w : Fin k) (U : List (Fin k)) :=
  ∃ s A B, w ∉ B ∧ p = orient s (A++[w]) (B++w::U)

def tails (D : ℝ) (p : Rows (Fin k)) (x : Fin k → ℝ) :=
  tail D x p.top + tail D x p.bottom

theorem facing.tails_eq (h : facing p w U) (hw : D < x w) :
    tails D p x = tail D x U := by
  obtain ⟨s,A,B,_,rfl⟩ := h
  cases s <;> simp [tails,orient,tail_zero hw,tail_after hw]

theorem distance_aux (h₁ : (A++[w]).Nodup) (h₂ : ∀ i, i ∈ A++[w])
    (h₃ : (B++w::U).Nodup) (h₄ : ∀ i, i ∈ B++w::U)
    (hw : w ∉ B) (x : Fin k → ℝ) :
    position (A++[w]) x w - position (B++w::U) x w = spanLen U x := by
  have h₀ : w ∉ A := fun h ↦ h₁.disjoint h (by simp)
  have he := (spanLen_full h₁ h₂ x).trans (spanLen_full h₃ h₄ x).symm
  rw [position_at _ _ h₀,position_at _ _ hw]
  rw [spanLen_append,spanLen_append] at he
  simp [spanLen] at he ⊢
  linarith only [he]

theorem facing.distance (h : facing p w U) (hp : p.Valid) (hx : ∀ i, 0 < x i) :
    |p.jump x w| = spanLen U x := by
  obtain ⟨s,A,B,hw,rfl⟩ := h
  cases s <;> simp only [Rows.jump,orient]
  · rw [abs_sub_comm,distance_aux hp.1 (fun i ↦ (hp.2.2 i).1) hp.2.1
      (fun i ↦ (hp.2.2 i).2) hw,abs_of_nonneg (spanLen_nonneg _ hx)]
  rw [distance_aux hp.2.1 (fun i ↦ (hp.2.2 i).2) hp.1
    (fun i ↦ (hp.2.2 i).1) hw,abs_of_nonneg (spanLen_nonneg _ hx)]

theorem faces (he : Step p e q) :
    ∃ U, e.winner ∉ U ∧ facing p e.winner (U++[e.loser]) ∧
      facing q e.winner (e.loser::U) := by
  obtain ⟨_,A,B,U,hb,hu,hp,hq⟩ := he
  exact ⟨U,hu,⟨e.side,A,B,hb,hp⟩,e.side,A,B,hb,hq⟩

end Bank

end Traverse
end PMix.Fixed
