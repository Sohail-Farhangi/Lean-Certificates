module
public import Revision.DGPivot
public import Revision.DGAxis
public import Katznelson.ProbeHigh

/-! Prime approximations and the two Hamming graphs on a single axis. -/
@[expose] public section
noncomputable section
namespace Katznelson.DualGraph
open Finset
open Set TopologicalSpace Filter Topology Function
open FiniteRotation Spin
open CentralShift
open scoped Matrix.Norms.L2Operator


theorem tune {s : ℕ} (hs : 2 ≤ s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : ℕ, ∃ _ : Fact p.Prime, ∃ a : ℤ, (a : ZMod p) ≠ 0 ∧
        dist (rot (a • root p)) (rot (root s)) < δ := by
  obtain ⟨ε,hε,he⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous rot_cont) δ hδ
  obtain ⟨d,hd,h⟩ := DualGraph.chord hε
  have hh : 0 < ‖1-ch 1 (root s)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr
    (ch_one_ne (by simpa using root_nonzero (q := s) (n := 1) (by decide) (by simp; omega))).symm)

  obtain ⟨M,hM⟩ := exists_nat_gt (max Real.pi (1/min d ‖1-ch 1 (root s)‖))
  have hm := (max_lt_iff.mp hM).1.le
  have hM' : (0:ℝ) < M := Real.pi_pos.trans_le hm
  have hp : 1/(M:ℝ) < min d ‖1-ch 1 (root s)‖ := by
    rw [div_lt_iff₀ hM',mul_comm]
    exact (div_lt_iff₀ (lt_min hd hh)).mp (max_lt_iff.mp hM).2
  obtain ⟨p,hp',hp''⟩ := Nat.exists_infinite_primes (M^2+1)
  let _ : Fact p.Prime := ⟨hp''⟩
  have hu := (tuned (p := p) (by omega : M^2 < p) hm s 1).trans_lt hp
  refine ⟨p,⟨hp''⟩,tuning p s 1,?_,he (h _ _ ?_)⟩
  · intro ht
    rw [← Probes.sig_int,ht,Probes.sig_zero] at hu
    exact lt_irrefl _ (lt_min_iff.mp hu).2
  · simpa only [ch,one_smul] using (lt_min_iff.mp hu).1

structure Grid (M p d Q : ℕ) (δ : ℝ) where
  V : Type
  fin : Fintype V
  inhabit : Nonempty V
  E : V → V → Prop
  high : High E Q
  strict : ∀ a b, E a b → a ≠ b
  k : ℕ
  t : V → Fin M → ℕ
  w : Twin (k+2) → Spin
  cont : Continuous w
  ok : ∀ a b, E a b → ∀ x : Fin M → Twin (k+2), Span p d δ (fun l => w (x l))
    (fun l => w (pivot (k+2)^t b l * (pivot (k+2)^t a l)⁻¹ * x l)) 1

attribute [instance] Grid.fin Grid.inhabit

theorem grid {M s d Q : ℕ} {δ : ℝ} (hs : 2 ≤ s) (hδ : 0 < δ)
    (hq : 2 ≤ Q) (hd : 3*Q ≤ d) (hm : d < M) : Nonempty (Grid M s d Q δ) := by
  obtain ⟨p,hp,a,ha,hr⟩ := tune hs (half_pos hδ)
  obtain ⟨A⟩ := source (1/(p:ℝ)) p (half_pos hδ)
  have hg := (Hamming.uniform_exception hq ha
    ((Hamming.budget_bound (p := p) (by omega : 0 < Q)).trans (by omega)) hm).2
  refine ⟨⟨Hamming.Word M p,inferInstance,inferInstance,Hamming.arc (a:ZMod p) d,?_,?_,
    A.p,fun x i => (x i).val,A.w,A.cont,?_⟩⟩
  · intro c
    obtain ⟨x,y,_,h,k⟩ := hg c
    exact ⟨x,y,h,k⟩
  · rintro x _ h rfl
    simp [Hamming.arc,Ne.symm ha] at h
    omega
  intro x y h g
  refine ⟨Finset.univ.filter (fun l => y l - x l ≠ (a:ZMod p)),h,fun l hl => ?_⟩
  have ht : y l = x l + (a:ZMod p) :=
    sub_eq_iff_eq_add'.mp (by simpa using hl)
  obtain ⟨j,hj⟩ := lift_step ht
  have hv : (y l).val • root p - (x l).val • root p = a • root p := by
    rw [← natCast_zsmul,← natCast_zsmul,← sub_smul,hj,add_smul,mul_smul,natCast_zsmul,
      root_order (NeZero.pos p),smul_zero,zero_add]
  have hw := A.ok _ _ (x l).val_lt.le (y l).val_lt.le (g l)
  change dist _ (rot ((y l).val • root p - (x l).val • root p) * _) < _ at hw
  rw [hv] at hw
  apply lt_of_le_of_lt (dist_triangle _ (rot (a • root p) * A.w (g l)) _)
  rw [twist_one,spin_right]
  linarith

end Katznelson.DualGraph
end
