module

public import PCoeff.TroveExtend
public import PCoeff.TroveCross

/-! # Locating the first crossing with control at all preceding cuts -/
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


def Breach (D T : ℝ) (p : Rows (Fin k)) (l : List (Arrow (Fin k))) (x z : Fin k → ℝ) :=
  ∃ q v y, ∃ e : Arrow (Fin k), (v ++ [e]) <+: l ∧ Walk p v q ∧ Widths v x y ∧
    Guard D T p v x z ∧ Ends q e.winner e.loser ∧
    D < y e.loser ∧ y e.loser < y e.winner ∧
    T < height q (undo v z) e.loser + height q (undo v z) e.winner

theorem first (h : Walk p l r) (hp : p.Valid) (hw : Widths l x y)
    (hs : Safe D T x (height p z)) :
    Guard D T p l x z ∨ Breach D T p l x z := by
  induction h generalizing x z with
  | nil => exact Or.inl (Trove.empty hs)
  | @cons p q r e l he hl ih =>
    obtain ⟨u,hu,hy⟩ := hw
    by_cases ha : Safe D T u (height q (undo [e] z))
    · rcases ih (he.valid hp) hy ha with h₀|⟨q',v,y',e',⟨a,ha'⟩,hv,hw',hg,hh,h₁,h₂,h₃⟩
      · exact Or.inl (Trove.extend he hu hs h₀)
      right
      refine ⟨q',e::v,y',e',⟨a,congrArg (List.cons e) ha'⟩,.cons he hv,
        ⟨u,hu,hw'⟩,Trove.extend he hu hs hg,hh,h₁,h₂,?_⟩
      have h₀ : Walk p [e] q := .cons he (.nil q)
      rwa [show e::v = [e]++v from rfl,undo_append h₀ hv]
    obtain ⟨h₀,h₁⟩ := at_step he hp hu hs ha
    refine Or.inr ⟨p,[],x,e,⟨l,rfl⟩,.nil _,⟨hu.1,rfl⟩,Trove.empty hs,he.ends,h₀,hu.2.1,?_⟩
    simpa [undo,product] using h₁

end Trove
end Bank
end Traverse
end PMix.Fixed
