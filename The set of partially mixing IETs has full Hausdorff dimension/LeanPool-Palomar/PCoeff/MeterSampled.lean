module

public import PCoeff.MeterGrid

/-! # Spaced observations charge disjoint parts of an orbit segment -/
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


namespace Meter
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


theorem sampled (Z : Floor W p x z d P) (hx : Independent x)
    (hg : |p.jump x l| ≤ x l) (hf : Keel.Facing β (L p x l) (R p x l))
    (hu : u ∈ Ico 0 (x i)) (hy : y ∈ Ico 0 (height p z i))
    (hv : v ∈ Ico 0 (x j)) (hb : b ∈ Ico 0 (height p z j))
    (he : W.V.move t (P (L p x i+u) y) = P (L p x j+v) b)
    (hc : Count x l β i j (v-u) c)
    (hG : G ⊆ Ico 0 (x l)) (hτ : 0 ≤ τ) (ht : N*τ ≤ t)
    (hT : 2*(x l*height p z l) ≤ τ*|p.jump x l|) :
    ticks W (inside P p x z l G) τ (P (L p x i+u) y) N ≤ c := by
  induction N generalizing u y i t c with
  | zero =>
    rw [ticks,Finset.range_zero,Finset.sum_empty]
    obtain ⟨c',h₀,h₁,_⟩ := PathCost.count Z hg hf hu hy hv hb (by simpa using ht) he
    exact h₀.trans_eq (Count.unique hx h₁ hc)
  | succ N ih =>
    obtain ⟨m,w,a,c',hw,ha,he',hp,hc'⟩ := segment Z hg hf hu hy hτ
    have h₀ : N*τ ≤ t-τ := by push_cast at ht; linarith only [ht]
    have h₁ : W.V.move (t-τ) (P (L p x m+w) a) = P (L p x j+v) b := by
      rw [← he',← W.V.add,add_sub_cancel,he]
    obtain ⟨c'',_,hc'',_⟩ := PathCost.count Z hg hf hw ha hv hb
      ((mul_nonneg (Nat.cast_nonneg _) hτ).trans h₀) h₁
    have hh := hc'.join hc''
    rw [show w-u+(v-w) = v-u by ring] at hh
    rw [forward,he',Count.unique hx hc hh]
    refine add_le_add ?_ (ih hw ha h₁ hc'' h₀)
    by_cases h : P (L p x m+w) a ∈ inside P p x z l G
    · rw [Set.indicator_of_mem h]
      obtain ⟨r,hr,y',hy',h'⟩ := h
      obtain ⟨rfl,_,_⟩ := coords Z hw (hG hr) ha hy' h'
      exact spaced Z hx hg hf hu hy hw ha hτ he' hc' hT
    rw [Set.indicator_of_notMem h]
    exact hp

end Meter
end Riding
end Defect
end PMix.Fixed
