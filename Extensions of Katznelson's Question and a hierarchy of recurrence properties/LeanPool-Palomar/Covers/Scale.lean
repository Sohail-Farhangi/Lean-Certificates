module
public import Covers.Pair

/-! Stable common visits and the exclusion rule, with independent thresholds in the safe interval. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Charts
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Eleven

open Tower Spin

structure Scale extends Atlas where
  τ : ℝ
  ε : ℝ
  pos : 0 < τ
  tol : 0 < ε
  small : ε < 1/4
  hit : ∀ x, ∃ i, 3*τ < pass toAtlas i x
  close : ∀ i x y, dist x y < ε → |pass toAtlas i x - pass toAtlas i y| < τ

theorem scale : Nonempty Scale := by
  obtain ⟨A⟩ := lemma27_1
  obtain ⟨τ,ht,h⟩ := uniform A
  choose d hd hp using fun i => Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (pass_cont A i)) τ ht
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image d Finset.univ_nonempty
  refine ⟨⟨A,τ,min (1/8) (d i),ht,lt_min (by norm_num) (hd i),
    (min_le_left _ _).trans_lt (by norm_num),h,?_⟩⟩
  intro j x y he
  rw [← Real.dist_eq]
  exact hp j (he.trans_le ((min_le_right _ _).trans (hi j (Finset.mem_univ j))))

variable (S : Scale)
def val (i : Index) (x : Pair) := pass S.toAtlas i x

theorem overlap {x y : Pair} (h : dist x y < S.ε) :
    ∃ i, 2*S.τ < val S i x ∧ 2*S.τ < val S i y := by
  obtain ⟨i,hi⟩ := S.hit x
  have he := (abs_lt.mp (S.close i x y h)).2
  unfold val
  exact ⟨i,by linarith [S.pos],by linarith⟩

def Turned (ε : ℝ) (x y : Pair) :=
  dist y.1 (quarter * x.1) < ε ∨ dist y.2 (quarter⁻¹ * x.2) < ε

theorem exclude {x y : Pair} (h : Turned S.ε x y) (i : Index)
    (hx : S.τ ≤ val S i x) : val S i y < 0 := by
  obtain ⟨ha,hb⟩ := le_min_iff.mp hx
  unfold val
  rcases h with h|h
  · let z : Pair := (quarter * x.1,y.2)
    have he := (abs_lt.mp (S.close i y z (by
      rw [Prod.dist_eq]; exact max_lt h (by simpa [z] using S.tol)))).2
    have hz : pass S.toAtlas i z ≤ -S.τ := by
      apply le_trans (min_le_left _ _)
      change S.f i (hopf (rot (root 4)*x.1)) ≤ _
      rw [hopf_turn,S.oddF]
      exact neg_le_neg ha
    linarith
  let z : Pair := (y.1,quarter⁻¹ * x.2)
  have he := (abs_lt.mp (S.close i y z (by
    rw [Prod.dist_eq]; exact max_lt (by simpa [z] using S.tol) h))).2
  have hz : pass S.toAtlas i z ≤ -S.τ := by
    apply le_trans (min_le_right _ _)
    change S.h i (hopf (quarter⁻¹*x.2)) ≤ _
    rw [back,S.oddH]
    exact neg_le_neg hb
  linarith

end Katznelson.Eleven.Charts
end
