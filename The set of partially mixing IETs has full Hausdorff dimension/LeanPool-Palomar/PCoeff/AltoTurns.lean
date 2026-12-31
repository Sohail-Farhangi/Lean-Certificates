module

public import PCoeff.PatrolCarry
public import PCoeff.PatrolLaunch
public import PCoeff.MeterTimed

/-! # A zero coordinate forces exact complete turns -/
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


namespace Alto
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter

open Patrol Matrix
variable {J : List (Arrow (Fin k))}


theorem turns (Z : Floor W p x z d P)
    (hx : Independent x) (hg : |p.jump x l| ≤ x l) (ht : 0 ≤ t)
    (hu : u ∈ Ico 0 (x l)) (hv : u+s ∈ Ico 0 (x l)) (hy : y ∈ Ico 0 (height p z l))
    (he : P (L p x l+u) y ∉ miss W s t)
    (hf : Grid f) (hs : x ⬝ᵥ f = s) (hl : f l = 0) :
    ∃ n : ℕ, s = n*p.jump x l ∧ t = n*height p z l := by
  obtain ⟨β,hb⟩ : ∃ β, Keel.Facing β (L p x l) (R p x l) := by
    rcases le_total (R p x l) (L p x l) with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  obtain ⟨o,_,ho⟩ := Finset.exists_min_image Finset.univ (height p z) ⟨l,Finset.mem_univ l⟩
  obtain ⟨N,hN⟩ := exists_nat_gt ((y+t)/height p z o)
  obtain ⟨j,v,b,c,hv',hb',he',_,hc,hr⟩ := Meter.timed Z hg hb
    (fun a ↦ ho a (Finset.mem_univ a)) hu hy ht ((div_lt_iff₀ (Z.high o)).mp hN)
  have he₀ : W.H.move s (P (L p x l+u) y) = W.V.move t (P (L p x l+u) y) := not_not.mp he
  rw [Z.along l _ _ _ hu hv (by rw [← height_roof]; exact hy)] at he₀
  obtain ⟨rfl,rfl,rfl⟩ := coords Z hv hv' hy hb' (he₀.trans he')
  have hc₀ : Count x l β l l (u+s-u) 0 :=
    ⟨f,hf,by rwa [add_sub_cancel_left],by simp [hl]⟩
  obtain ⟨n,h₁,h₂⟩ := (hr (hc.unique hx hc₀) rfl).2
  exact ⟨n,by rwa [add_sub_cancel_left] at h₁,by linarith only [h₂]⟩

end Alto
end Riding
end Defect
end PMix.Fixed
