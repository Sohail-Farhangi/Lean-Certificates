module
public import Revision.DGNets

/-! Lemma 14.1: two independently high graphs with simultaneous central rotation. -/
@[expose] public section
noncomputable section
namespace Katznelson.DualGraph
open Finset
open Set TopologicalSpace Filter Topology Function
open FiniteRotation Spin
open CentralShift
open scoped Matrix.Norms.L2Operator


namespace Wheel
open Classical
variable {m q : ℕ} {κ : ℝ} {O : Head m κ}
    (W : Wheel q O.S.P O.δ) {I : Plan O W.clock.r}
    (A : Axes I q (Fintype.card (W.clock.V → Fin q)))

set_option maxHeartbeats 1400000 in
theorem see_edge (a b : W.clock.V × A.V) (hab : A.One W.clock.E W.clock.last a b)
    (u v : A.V) (huv : A.Both u v) (x y : (W.L A).G) :
    A.F.edge (W.see A (x,y))
      (W.see A ((show (W.L A).G from (W.leftNet A).step a b)*x,(show (W.L A).G from (W.rightNet A).step u v)*y))
      (some (W.clock.last b.1)) := by
  obtain ⟨he,w,hw,hb⟩ := hab
  refine ⟨fun i => W.ok a.1 b.1 he i (x (.inl i)),fun i => ?_⟩
  refine ⟨by unfold lead; split <;> simp,.inr rfl,?_,
    (A.G i).ok _ _ (huv i) (fun l => y (.inr ⟨i,l⟩))⟩
  by_cases hi : i = W.clock.last b.1
  · subst i
    have hr : (A.G (W.clock.last b.1)).E (a.2 (W.clock.last b.1)) (b.2 (W.clock.last b.1)) := by
      rw [hb,Function.update_self]
      exact hw
    rw [lead,ite_eq_left rfl]
    exact (A.G _).ok _ _ hr (fun l => x (.inr ⟨_,l⟩))
  have hz : b.2 i = a.2 i := by rw [hb,Function.update_of_ne hi]
  refine ⟨∅,by simp,fun l _ => ?_⟩
  let f := A.G i
  change dist (f.w (pivot (f.k+2)^f.t (b.2 i) l *
    (pivot (f.k+2)^f.t (a.2 i) l)⁻¹ * (show Twin (f.k+2) from x (.inr ⟨i,l⟩))))
    (twist _ (lead _ i) * f.w (x (.inr ⟨i,l⟩))) < _
  rw [hz,mul_inv_cancel,one_mul,lead,ite_eq_right (fun h => hi (Option.some.inj h).symm),
    twist_zero,one_mul,dist_self]
  exact (A.F.A i).pos

theorem finish [NeZero W.clock.r] (hk : κ < 1) {δ : ℝ} (he : 5*κ < δ) :
    ∃ f : (W.leftNet A).L.G × (W.rightNet A).L.G → Spin, Continuous f ∧
      Good m (W.leftNet A) (W.rightNet A) f δ := by
  obtain ⟨f,hf,h⟩ := A.F.smooth hk
  refine ⟨f ∘ W.see A,hf.comp (W.see_cont A),fun a b hab u v huv x y => ?_⟩
  have ht := (h _ _ _ (W.see_edge A a b hab u v huv x y)).trans_lt he
  rw [show mult (some (W.clock.last b.1)) = 1 from rfl,twist_one] at ht
  exact ht

end Wheel

theorem lemma14_1 {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (A B : Network q) (f : A.L.G × B.L.G → Spin), Continuous f ∧ Good m A B f δ := by
  classical
  let κ := min (δ/6) (1/2)
  have hk : 0 < κ := by unfold κ; positivity
  have hk' : κ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have he : 5*κ < δ := by have : κ ≤ δ/6 := min_le_left _ _; linarith
  obtain ⟨O⟩ := head_exists hm hk
  obtain ⟨W⟩ := wheel hq O.S.hp O.pos
  let _ : NeZero W.clock.r := ⟨W.pos.ne'⟩
  obtain ⟨I⟩ := plan_exists O W.clock.r
  obtain ⟨A⟩ := axes I q (Fintype.card (W.clock.V → Fin q))
  exact ⟨_,_,W.finish A hk' he⟩

end Katznelson.DualGraph
end
