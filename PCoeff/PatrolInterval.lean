module

public import PCoeff.PatrolGate

/-! # One short sampling interval charges every new entrance -/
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


namespace Patrol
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


theorem interval (Z : Floor W p x z d P) (hg : 4*|p.jump x l| ≤ x l)
    (hd : Keel.Facing β (L p x l) (R p x l))
    (hu : u ∈ Ico 0 (x i)) (hy : y ∈ Ico 0 (height p z i)) (ht : 0 ≤ τ)
    (hT : 2*(τ*|p.jump x l|) ≤ x l*height p z l) :
    ∃ j v b c, v ∈ Ico 0 (x j) ∧ b ∈ Ico 0 (height p z j) ∧
      W.V.move τ (P (L p x i+u) y) = P (L p x j+v) b ∧
      Count x l β i j (v-u) c ∧ c ≤ (inside P p x z l (Ico 0 (x l))).indicator
        (fun _ ↦ (1:ℝ)) (W.V.move τ (P (L p x i+u) y)) := by
  obtain ⟨o,_,ho⟩ := Finset.exists_min_image Finset.univ (height p z) ⟨i,Finset.mem_univ i⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((y+τ)/height p z o)
  obtain ⟨j,v,b,c,hv,hb,h,_,h₁,h₂⟩ := gate Z hg hd
    (fun a ↦ ho a (Finset.mem_univ a)) hu hy ht hT ((div_lt_iff₀ (Z.high o)).mp hn)
  refine ⟨j,v,b,c,hv,hb,h,h₁,h₂.trans ?_⟩
  split
  · next he =>
      subst j
      rw [h,Set.indicator_of_mem (show P (L p x l+v) b ∈ inside P p x z l (Ico 0 (x l))
        from ⟨v,hv,b,hb,rfl⟩)]
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

end Patrol
end Riding
end Defect
end PMix.Fixed
