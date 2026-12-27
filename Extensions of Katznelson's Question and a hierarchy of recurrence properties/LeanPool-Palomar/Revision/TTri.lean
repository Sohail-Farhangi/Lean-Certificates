module
public import Revision.TPool
public import Revision.TControl

/-! Closed triangular motions preserve all prefix fibers and their group differences. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


variable {n : ℕ}
def Agree (k : ℕ) (x y : X n) :=
  x.1 = y.1 ∧ ∀ i : Fin n, i.val < k → x.2 i = y.2 i

def Tri (g : Motion (X n)) (d : Base) :=
  (∀ x, (g.home x).1 = d+x.1) ∧ ∀ (i : Fin n) (x y : X n), Agree i.val x y →
    ((g.home x).2 i)⁻¹ * (g.home y).2 i = (x.2 i)⁻¹ * y.2 i

variable {g h : Motion (X n)} {d e : Base} {x y : X n} {k : ℕ}

theorem Agree.down (h : Agree k x y) {l : ℕ} (hl : l ≤ k) : Agree l x y :=
  ⟨h.1,fun _ hi => h.2 _ (hi.trans_le hl)⟩

theorem Tri.same (hg : Tri g d) (a : Agree k x y) : Agree k (g.home x) (g.home y) := by
  refine ⟨by rw [hg.1,hg.1,a.1],fun i hi => ?_⟩
  apply inv_mul_eq_one.mp
  rw [hg.2 i x y (a.down hi.le),a.2 i hi,inv_mul_cancel]

theorem Tri.back (hg : Tri g d) (a : Agree k (g.home x) (g.home y)) : Agree k x y := by
  have hh := a.1
  rw [hg.1,hg.1] at hh
  refine ⟨add_left_cancel hh,?_⟩
  suffices ∀ j ≤ k, Agree j x y from (this k le_rfl).2
  intro j
  induction j with
  | zero => exact fun _ => ⟨add_left_cancel hh,fun _ h => by omega⟩
  | succ j ih =>
    intro hj
    have b := ih (by omega)
    refine ⟨b.1,fun i hi => inv_mul_eq_one.mp ?_⟩
    rw [← hg.2 i x y (b.down (by omega)),a.2 i (by omega),inv_mul_cancel]

theorem Tri.comp (hg : Tri g d) (hh : Tri h e) : Tri (g*h) (d+e) :=
  ⟨fun x => by simp only [prod_home,hg.1,hh.1,add_assoc],
   fun i x y a => (hg.2 _ _ _ (hh.same a)).trans (hh.2 _ _ _ a)⟩

theorem Tri.inv (hg : Tri g d) : Tri g⁻¹ (-d) := by
  constructor
  · intro x
    have he := hg.1 (g.home.symm x)
    rw [Homeomorph.apply_symm_apply] at he
    rw [inv_home,he,neg_add_cancel_left]
  intro i x y a
  have hu : Agree i.val (g.home (g.home.symm x)) (g.home (g.home.symm y)) := by simpa using a
  simpa using (hg.2 _ _ _ (hg.back hu)).symm

theorem tri_id : Tri (1 : Motion (X n)) 0 := ⟨by simp,fun _ _ _ _ => rfl⟩

theorem Tri.pow (hg : Tri g d) (a : ℕ) : Tri (g^a) (a • d) := by
  induction a with
  | zero => simpa using (tri_id (n := n))
  | succ a ih => rw [pow_succ,succ_nsmul]; exact ih.comp hg

theorem Tri.zpow (hg : Tri g d) (a : ℤ) : Tri (g^a) (a • d) := by
  cases a with
  | ofNat a => simpa using hg.pow a
  | negSucc a =>
    rw [Int.negSucc_eq,neg_smul,zpow_neg,← Nat.cast_succ,natCast_zsmul,zpow_natCast]
    exact (hg.pow _).inv

theorem tri_closed (d : Base) : IsClosed {g : Motion (X n) | Tri g d} := by
  have hc (x : X n) : Continuous (fun f : Motion (X n) => f.home x) :=
    eval_cont continuous_id continuous_const
  simp only [Tri,Set.ofPred_and,Set.ofPred_forall]
  exact (isClosed_iInter fun x => isClosed_eq (hc x).fst continuous_const).inter
    (isClosed_iInter fun i => isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_iInter fun _ =>
      isClosed_eq (((continuous_apply i).comp (hc x).snd).inv.mul ((continuous_apply i).comp (hc y).snd)) continuous_const)

end Katznelson.Stack
end
