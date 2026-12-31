module

public import PCoeff.ThornStrips

/-! # Detecting a right cut by the opposite end of a segment -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Tide
open Prism

open Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}

namespace Back


def strip (A : List (Fin k)) (x : Fin k → ℝ) (i : Fin k) (d : ℝ) :=
  piece A x i ∩ Ici (position A x i + x i - d)

def ends (p : Rows (Fin k)) (x : Fin k → ℝ) (d : ℝ) :=
  ⋃ i, strip p.top x i d

theorem safe (hp : p.Valid) (hx : ∀ j, 0 < x j) (hd : 0 ≤ d)
    (ha : a+d ∈ base x) (h : a+d ∉ near p x d) :
    a ∉ ends p x d ∧ p.iet x (a+d) = p.iet x a+d := by
  obtain ⟨j,hj⟩ := hp.top_cover ha
  have ht : position p.top x j + d ≤ a+d :=
    not_lt.mp (fun hl ↦ h (mem_iUnion.mpr ⟨j,hj,hl⟩))
  have hm : a ∈ piece p.top x j :=
    ⟨le_of_add_le_add_right ht,(le_add_of_nonneg_right hd).trans_lt hj.2⟩
  refine ⟨?_,by rw [hp.iet_apply hx hj,hp.iet_apply hx hm]; ring⟩
  intro he
  obtain ⟨i,hi,hr⟩ := mem_iUnion.mp he
  have he' := piece_unique hx hi hm (hp.2.2 i).1 (hp.2.2 j).1
  subst i
  exact hj.2.not_ge (sub_le_iff_le_add.mp hr)

end Back

end Tide
end RankBand
end PMix.Fixed
