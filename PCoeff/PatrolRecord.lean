module

public import PCoeff.PatrolInterval

/-! # Sampling the terminal point of each short interval -/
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


theorem record (Z : Floor W p x z d P) (hg : 4*|p.jump x l| ≤ x l)
    (hd : Keel.Facing β (L p x l) (R p x l))
    (hu : u ∈ Ico 0 (x i)) (hy : y ∈ Ico 0 (height p z i)) (ht : 0 ≤ τ)
    (hT : 2*(τ*|p.jump x l|) ≤ x l*height p z l) (N : ℕ) :
    ∃ j v b c, v ∈ Ico 0 (x j) ∧ b ∈ Ico 0 (height p z j) ∧
      W.V.move (N*τ) (P (L p x i+u) y) = P (L p x j+v) b ∧
      Count x l β i j (v-u) c ∧ c ≤ ticks W (inside P p x z l (Ico 0 (x l)))
        τ (P (L p x i+u) y) N := by
  induction N generalizing i u y with
  | zero =>
    exact ⟨i,u,y,0,hu,hy,by rw [Nat.cast_zero,zero_mul,W.V.zero],
      by rw [sub_self]; exact Count.zero,by simp [ticks]⟩
  | succ N ih =>
    obtain ⟨m,w,a,c',hw,ha,he',hc',hp⟩ := interval Z hg hd hu hy ht hT
    obtain ⟨j,v,b,c,hv,hb,he,hc,h₁⟩ := ih hw ha
    refine ⟨j,v,b,c'+c,hv,hb,?_,?_,?_⟩
    · rwa [Nat.cast_succ,add_mul,one_mul,add_comm,W.V.add,he']
    · rw [show v-u = w-u+(v-w) by ring]
      exact hc'.join hc
    rw [forward]
    rw [← he'] at h₁
    exact add_le_add hp h₁

end Patrol
end Riding
end Defect
end PMix.Fixed
