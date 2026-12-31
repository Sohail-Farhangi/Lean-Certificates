module

public import PCoeff.LoftStatic
public import PCoeff.MirrorStart
public import PCoeff.MirrorCost

/-! # The signed criterion survives exchanging the two rows -/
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


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open PMix.Window PMix.Fixed.Absolute.Frame Matrix
variable {w : Fin k} {A : Matrix (Fin k) (Fin k) ℝ}


open Prism.Shape Prism.Hinge

theorem prefix_turn (hv : Suspend.height p v = 0) (i : Fin k) :
    position (turn p).top v i = position p.top v i := by
  have hh := congrFun hv i
  rw [height_eq,Suspend.up,dn,Pi.zero_apply] at hh
  change position p.bottom v i = _
  linarith only [hh]

theorem Split.turning (h : Split p A) : Split (turn p) Aᵀ := by
  refine ⟨?_,h.diag,fun i j ↦ h.whole j i⟩
  rw [transpose_transpose,← neg_sub,h.diff]
  ext i j
  rw [Matrix.neg_apply,basis_form,basis_form,height_turn,Pi.neg_apply]

theorem Q_transpose (A : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) :
    Q Aᵀ v = Q A v := by
  rw [Q,Q,B,B,vecMul_transpose,dotProduct_comm (A *ᵥ v),dotProduct_mulVec]

theorem Matched.turning (h : Matched p) : Matched (turn p) := by
  obtain ⟨w,ht,A,hs,ho⟩ := h
  refine ⟨w,?_,Aᵀ,hs.turning,?_⟩
  · intro v hv i
    rw [height_turn,neg_eq_zero] at hv
    rw [prefix_turn hv,prefix_turn hv]
    exact ht v hv i
  intro v hg hv hu
  rw [height_turn,neg_eq_zero] at hv
  rw [prefix_turn hv] at hu
  rw [Q_transpose]
  exact ho v hg hv hu

theorem Matched.budget (h : Matched p) (hp : Standard p) (hx : ∀ i, 0 < x i)
    (hi : Independent x) (hz : ∀ i, 0 < Suspend.height p z i)
    (hs : s ≠ 0) (f : Fin k → ℝ) : Budget p x f s := by
  rcases lt_or_gt_of_ne hs with hh|hh
  · have hu := h.bound hp hx hi hz (neg_pos.mpr hh) f
    rw [neg_neg] at hu
    unfold Budget
    rw [abs_of_neg hh]
    rw [rim,abs_of_neg hh] at hu
    have he := rim_both hp.1 hx f s
    rw [rim,abs_of_neg hh] at he
    exact ⟨hu,he.ge.trans hu⟩
  have hu := h.turning.bound (Mirror.standard hp) hx hi (z:=-z)
    (by rw [Mirror.vertical]; exact hz) hh f
  rw [rim,Mirror.matched hp.1 hx,abs_neg,abs_of_pos hh] at hu
  have he := rim_both hp.1 hx f s
  rw [rim,abs_of_pos hh] at he
  unfold Budget
  rw [abs_of_pos hh]
  exact ⟨he.le.trans hu,hu⟩

end Loft
end Relay
end RankBand
end PMix.Fixed
