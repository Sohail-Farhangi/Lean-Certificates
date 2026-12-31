module

public import PCoeff.ArcPair

/-! # A positive displacement vector forces each visited letter to move to the right -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Arc


theorem single_nn (hp : p.Valid) (hv : ∀ j, 0 ≤ v j)
    (hh : ∀ j, 0 ≤ height p v j) (hi : 0 < v i) (j : Fin k) :
    0 ≤ height p (Pi.single i 1) j := by
  rw [height_eq,Suspend.up,dn,← sub_eq_add_neg,sub_nonneg]
  rcases Shape.rank0 hp.2.1 hv (hp.2.2 i).2 (hp.2.2 j).2 with he|⟨he,hb⟩
  · rw [he]
    apply Shape.pos0
    intro o
    by_cases ho : o = i <;> simp [ho]
  rw [he]
  rcases Shape.rank0 hp.1 hv (hp.2.2 i).1 (hp.2.2 j).1 with ht|ht
  · have hn : i ≠ j := by
      intro hn
      subst j
      have hx := order_pair p.bottom hp.2.1 (hp.2.2 i).2 (hp.2.2 i).2
      rw [he,ite_eq_left rfl] at hx
      norm_num at hx
    have hr := order_pair p.top hp.1 (hp.2.2 i).1 (hp.2.2 j).1
    rw [ht,ite_eq_right hn,zero_add] at hr
    have h₁ := (Shape.rank0 hp.1 hv (hp.2.2 j).1 (hp.2.2 i).1).resolve_left
      (by rw [hr]; norm_num)
    have h₂ := hh j
    rw [height_eq,Suspend.up,dn] at h₂
    linarith only [h₁.2,h₂,hb,hi,hv j,side_eq hp hv hh hi]
  exact ht.1.ge

theorem right (hp : p.Valid) (hx : ∀ j, 0 < x j) (hv : ∀ j, 0 ≤ v j)
    (hh : ∀ j, 0 ≤ height p v j) (hi : 0 < v i) :
    0 ≤ p.jump x i := by
  have he := dual hp x (Pi.single i 1)
  rw [dotProduct_single_one] at he
  rw [he]
  exact Finset.sum_nonneg (fun j _ ↦ mul_nonneg (single_nn hp hv hh hi j) (hx j).le)

end Arc

end Strand

end Hinge

end Prism
end PMix.Fixed
