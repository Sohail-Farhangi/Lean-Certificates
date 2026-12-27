module
public import Revision.DGAxis
public import Revision.DGLevel
public import Katznelson.Pulse

/-! Two blending scales chosen before the axis count, and two after it. -/
@[expose] public section
noncomputable section
namespace Katznelson.DualGraph
open Finset
open Set TopologicalSpace Filter Topology Function
open FiniteRotation Spin


structure Head (m : ℕ) (κ : ℝ) where
  top : Blender Bool m κ
  mid : Blender Port top.s top.tol
  S : Scale mid.tol
  B : ℕ
  big : 0 < B
  slow : 1 / (B:ℝ) ≤ speed top.tol
  δ : ℝ
  pos : 0 < δ
  read : ∀ x y : Spin, ∀ e : ℤ, |e| ≤ 1 →
      dist y (twist S.P e*x) < δ → ∀ b : Port,
        |weight S y b - weight S x b| ≤ mid.tol ∧
        (0 < weight S x b → 0 < weight S y b → tag S y b = tag S x b + e)

variable {m n : ℕ} {κ : ℝ}

structure Plan (O : Head m κ) (n : ℕ) where
  core : Blender (Fin n → Label) O.mid.s O.mid.tol
  T : Scale core.tol
  block : Blender (Fin n) core.s core.tol

theorem head_exists (hm : 2 ≤ m) (hk : 0 < κ) : Nonempty (Head m κ) := by
  obtain ⟨U⟩ := blender Bool hm hk
  obtain ⟨V⟩ := blender Port U.order U.pos
  obtain ⟨S⟩ := scale_exists V.pos
  obtain ⟨δ,hδ,hd⟩ := light_test S V.pos
  have h := speed_pos U.pos
  obtain ⟨B,hB⟩ := exists_nat_one_div_lt h
  exact ⟨⟨U,V,S,B+1,Nat.succ_pos _,by simpa using hB.le,δ,hδ,hd⟩⟩

theorem plan_exists (O : Head m κ) (n : ℕ) [NeZero n] : Nonempty (Plan O n) := by
  obtain ⟨V⟩ := blender (Fin n → Label) O.mid.order O.mid.pos
  obtain ⟨S⟩ := scale_exists V.pos
  obtain ⟨A⟩ := blender (Fin n) V.order V.pos
  exact ⟨⟨V,S,A⟩⟩

variable {O : Head m κ} (I : Plan O n)
namespace Plan

def D := max I.T.P O.S.P + 1

abbrev Unit (d : ℕ) := Panel I.block.s I.D (n*O.B) d I.block.tol I.T.ν

structure Family where
  d : Fin n → ℕ
  A : ∀ i, I.Unit (d i)

theorem combine_bound (k : ℕ) {d : Fin n → ℤ} {c : ℤ}
    (hd : Bounded I.T.P d) (hc : |c| ≤ (O.S.P:ℤ)+1) (i : Fin n) :
    |combine k c d i| ≤ (I.D:ℤ) := by
  unfold combine D
  have hu := hd i
  split_ifs
  · omega
  · omega
  · rw [abs_zero]; positivity

end Plan

end Katznelson.DualGraph
end
