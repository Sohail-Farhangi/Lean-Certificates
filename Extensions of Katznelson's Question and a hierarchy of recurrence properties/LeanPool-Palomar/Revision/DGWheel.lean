module
public import Revision.DGClock
public import Revision.DGPivot
public import Katznelson.Signed
public import Katznelson.Pulse

/-! Realize the shift-graph clock by powers of a central translation. -/
@[expose] public section
noncomputable section
namespace Katznelson.DualGraph
open Finset
open Set TopologicalSpace Filter Topology Function
open FiniteRotation Spin
open CentralShift
open scoped Matrix.Norms.L2Operator


structure Wheel (q p : ℕ) (δ : ℝ) where
  n : ℕ
  clock : Clock q n
  pos : 0 < clock.r
  k : ℕ
  w : Twin (k+2) → Spin
  cont : Continuous w
  ok : ∀ a b, clock.E a b → ∀ i, ∀ x : Twin (k+2),
    dist (w (pivot (k+2)^clock.tick b i * (pivot (k+2)^clock.tick a i)⁻¹ * x))
      (twist p (lead (some (clock.last b)) i)*w x) < δ

theorem wheel {q p : ℕ} (hq : 2 ≤ q) (hp : 0 < p) {δ : ℝ} (hδ : 0 < δ) :
    Nonempty (Wheel q p δ) := by
  obtain ⟨ε,hε,he⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous rot_cont) (δ/2) (half_pos hδ)
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hε
  let n := N+1
  have hn : 0 < n := Nat.succ_pos _
  obtain ⟨C⟩ := clock n q
  let L := Finset.univ.sup (fun a : C.V => Finset.univ.sup (C.tick a))
  have hb (a : C.V) (i : Fin C.r) : C.tick a i ≤ L :=
    (Finset.le_sup (f := C.tick a) (mem_univ i)).trans
      (Finset.le_sup (f := fun a => Finset.univ.sup (C.tick a)) (mem_univ a))
  let θ := 1/(n:ℝ)/p
  obtain ⟨A⟩ := source θ L (half_pos hδ)
  obtain ⟨v,_,_⟩ := C.high (fun _ => ⟨0,by omega⟩)
  refine ⟨⟨n,C,(C.last v).pos,A.p,A.w,A.cont,?_⟩⟩
  intro a b hab i x
  have hw := A.ok _ _ (hb a i) (hb b i) x
  apply lt_of_le_of_lt (dist_triangle _ _ _)
  refine lt_of_lt_of_eq (add_lt_add hw ?_) (add_halves δ)
  rw [spin_right,twist]
  apply he
  by_cases hi : i = C.last b
  · subst i
    rw [C.main,C.zero _ _ (C.up _ _ hab),zero_smul,sub_zero,lead,ite_eq_left rfl,one_smul,
      ← AddCircle.coe_nsmul,nsmul_eq_mul,root]
    have hc : (n:ℝ)*θ = 1/(p:ℝ) := by
      unfold θ
      rw [← mul_div_assoc,mul_one_div,div_self (by positivity)]
    rwa [hc,dist_self]
  obtain ⟨h₁,h₂⟩ := C.side a b hab i hi
  rw [lead,ite_eq_right (fun h => hi (Option.some.inj h).symm),zero_smul,dist_zero_right]
  rcases show C.tick a i = C.tick b i ∨ C.tick a i = C.tick b i + 1 by omega with h|h
  · simpa [h] using hε
  rw [h,succ_nsmul,sub_add_cancel_left,norm_neg]
  have h₀ : 0 ≤ θ := by unfold θ; positivity
  refine (Tower.torus_bound θ).trans_lt ?_
  rw [abs_of_nonneg h₀]
  exact (div_le_self (by positivity) (by exact_mod_cast hp : (1:ℝ) ≤ p)).trans_lt
    (by simpa [n] using hN)

end Katznelson.DualGraph
end
