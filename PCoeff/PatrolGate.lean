module

public import PCoeff.PatrolLand

/-! # A short segment with an entrance ends within the column -/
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

theorem gate (Z : Floor W p x z d P) (hg : 4*|p.jump x l| ≤ x l)
    (hd : Keel.Facing β (L p x l) (R p x l))
    (hK : ∀ j, M ≤ height p z j) (hu : u ∈ Ico 0 (x i))
    (hy : y ∈ Ico 0 (height p z i)) (ht : 0 ≤ t)
    (hT : 2*(t*|p.jump x l|) ≤ x l*height p z l) (hn : y+t < N*M) :
    ∃ j v b c, v ∈ Ico 0 (x j) ∧ b ∈ Ico 0 (height p z j) ∧
      W.V.move t (P (L p x i+u) y) = P (L p x j+v) b ∧
      0 ≤ c ∧ Count x l β i j (v-u) c ∧
      c ≤ if j = l then 1 else 0 := by
  induction N generalizing t i u y with
  | zero => simp at hn; exact (hn.not_ge (add_nonneg hy.1 ht)).elim
  | succ N ih =>
    rcases lt_or_ge (y+t) (height p z i) with h|h
    · exact ⟨i,u,y+t,0,hu,⟨add_nonneg hy.1 ht,h⟩,Z.up ..,le_rfl,
        by rw [sub_self]; exact Count.zero,by split <;> norm_num⟩
    obtain ⟨o,a,ha',he,hf⟩ := Keel.step Z hu y
    have hb : 0 ≤ y+t-height p z i := sub_nonneg.mpr h
    have hz : (0:ℝ) ∈ Ico 0 (height p z o) := ⟨le_rfl,Z.high _⟩
    have ho := crossing Z.valid Z.widths (by linarith only [hg,Z.widths l]) hd hu ha' he
    have hn' : 0+(y+t-height p z i) < N*M := by
      push_cast at hn
      linarith only [hn,hK i]
    have hT' : 2*((y+t-height p z i)*|p.jump x l|) ≤ x l*height p z l := by
      linarith only [hT,mul_le_mul_of_nonneg_right hy.2.le (abs_nonneg (p.jump x l))]
    have ht' : W.V.move t (P (L p x i+u) y) =
        W.V.move (y+t-height p z i) (P (L p x o+a) 0) := by
      rw [← hf,← W.V.add,show height p z i-y+(y+t-height p z i) = t by ring]
    by_cases heq : i ≠ l ∧ o = l
    · obtain ⟨hi,rfl⟩ := heq
      obtain ⟨v,b,hv,hb',he',hc'⟩ := landing Z ha' (fresh Z hi hu he) hb hg hT' β
      refine ⟨_,_,_,1,hv,hb',ht'.trans he',zero_le_one,?_,by simp⟩
      have hh := ho.join hc'
      rw [show a-u+(v-a) = v-u by ring,enter,ite_eq_left ⟨hi,rfl⟩,add_zero] at hh
      exact hh
    obtain ⟨j,v,b,c,hv,hb',he',hc,hm,hr⟩ := ih ha' hz hb hT' hn'
    refine ⟨j,v,b,c,hv,hb',ht'.trans he',hc,?_,hr⟩
    have hh := ho.join hm
    rw [show a-u+(v-a) = v-u by ring,enter,ite_eq_right heq,zero_add] at hh
    exact hh

end Patrol
end Riding
end Defect
end PMix.Fixed
