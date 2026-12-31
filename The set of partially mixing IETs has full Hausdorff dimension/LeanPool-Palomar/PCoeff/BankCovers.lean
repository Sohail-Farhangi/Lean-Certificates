module

public import PCoeff.BankAfter

/-! # A uniform surplus bound over every prefix of a return -/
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


def Covers (D T E : ℝ) (p : Rows (Fin k)) (l : List (Arrow (Fin k)))
    (x z : Fin k → ℝ) :=
  ∀ ⦃q v y i j⦄, v <+: l → Walk p v q → Widths v x y → Ends q i j →
    high D T q y (height q (undo v z)) i →
      credit D q y (height q (undo v z)) i ≤ cap k D T + E

theorem Covers.initial (h : Covers D T E p l x z) (hx : ∀ i, 0 < x i)
    (he : Ends p w i) (ha : high D T p x (height p z) w) :
    credit D p x (height p z) w ≤ cap k D T + E := by
  have hn : undo [] z = z := by simp [undo,product]
  have hh := h (v:=[]) List.nil_prefix (.nil p) (show Widths [] x x from ⟨hx,rfl⟩) he
  rw [hn] at hh; exact hh ha

theorem Covers.next (h : Covers D T E p (e::l) x z) (he : Step p e q)
    (hx : WidthStep e x y) : Covers D T E q l y (undo [e] z) := by
  intro r v u i j hv hw hm hn
  have ht : (e::v) <+: e::l := by
    obtain ⟨a,rfl⟩ := hv
    exact ⟨a,rfl⟩
  have hh := h ht (.cons he hw) ⟨y,hx,hm⟩ hn
  have ha : Walk p [e] q := .cons he (.nil q)
  rwa [show e::v = [e]++v from rfl,undo_append ha hw] at hh

end Bank

end Traverse
end PMix.Fixed
