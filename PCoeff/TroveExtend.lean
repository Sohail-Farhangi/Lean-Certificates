module

public import PCoeff.TroveGuard

/-! # Extending height control by an initial step -/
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


namespace Trove
variable {F₀ : Fin k → ℝ}


theorem empty (hp : Safe D T x (height p z)) : Guard D T p [] x z := by
  intro q v y hv hw hx
  obtain rfl : v = [] := List.eq_nil_of_prefix_nil hv
  cases hw
  obtain rfl := hx.2
  simpa [undo,product] using hp

theorem extend (he : Step p e q) (hx : WidthStep e x y) (hp : Safe D T x (height p z))
    (hg : Guard D T q l y (undo [e] z)) : Guard D T p (e::l) x z := by
  intro r v X hv hw hX
  cases v with
  | nil =>
    cases hw
    obtain rfl := hX.2
    simpa [undo,product] using hp
  | cons a v =>
    obtain ⟨w,hw'⟩ := hv
    obtain ⟨rfl,hl⟩ := List.cons.inj hw'
    cases hw with
    | cons h₁ h₂ =>
      obtain rfl := (he.unique h₁ rfl).2
      obtain ⟨u,hu,ht⟩ := hX
      obtain rfl : y = u := by
        ext m
        by_cases hm : m = a.winner
        · rw [hm,hx.2.2.1,hu.2.2.1]
        rw [hx.2.2.2 _ hm,hu.2.2.2 _ hm]
      have h : Walk p [a] _ := .cons he (.nil _)
      rw [show a::v = [a]++v from rfl,undo_append h h₂]
      exact hg ⟨w,hl⟩ h₂ ht

end Trove
end Bank
end Traverse
end PMix.Fixed
