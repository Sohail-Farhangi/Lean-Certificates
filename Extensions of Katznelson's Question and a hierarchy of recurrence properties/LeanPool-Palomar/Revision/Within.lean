module
public import Revision.Zone

/-! Carry all older requirements while obtaining simultaneous period averages. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory
open Sampler


open NilBohr.Alweiss
variable {A : Model} {j : ℕ} {L : Finset C(Ω,ℝ)} {δ ε : ℝ}
  {B : ℕ} {L' : Finset C(Spin,ℝ)}
  (W : Upgrade A.q 1 B j ε δ L')

def raw (z : Spin) : Ω := W.P ∘ run W.p z

theorem raw_step (z : Spin) (i : ℤ) :
    σ i (raw W z) = raw W (rot (i • root W.p)*z) := by
  change W.P ∘ σ i (run W.p z) = _
  rw [run_shift]
  rfl

theorem raw_approx (z : Spin) : approxRun A.q δ (raw W z) := by
  intro i
  have h := W.action 1 (Set.mem_insert _ _) (run W.p z i)
  simp only [one_smul] at h
  have hv : run W.p z (i+1) = rot (root W.p)*run W.p z i := by
    simp only [run,add_smul,one_smul,add_comm (i • root W.p),rot_add,mul_assoc]
  simpa only [raw,Function.comp_apply,hv] using h.le

theorem zone_ok (hh : δ < ε) (hl : ∀ F ∈ L, A.view F ∈ L')
    (hs : ∀ x, approxRun A.q δ x → x ∈ A.readable L ε)
    (ht : ∀ z y, dist z y < 2*δ → dist (A.p z) (A.p y) < ε) (z : Spin) :
    A.paint (raw W z) ∈ zone A L ε W.p W.D := by
  refine ⟨⟨(hs _ (raw_approx W z)).1,mem_iInter₂.mpr fun d hd => ?_⟩,
    mem_iInter₂.mpr fun F hF => ?_⟩
  · change dist (A.p (W.P (run W.p z d))) (A.p (W.P (run W.p z 1))) < ε
    apply ht
    have hv := W.action d (Set.mem_insert_of_mem _ hd) z
    have hw := W.action 1 (Set.mem_insert _ _) z
    simp only [run,natCast_zsmul,one_smul]
    rw [one_smul] at hw
    exact (dist_triangle_right _ _ (rot (root A.q)*W.P z)).trans_lt
      (by linarith)
  let f (i : Fin W.p) := F (σ i.val (A.paint (raw W z)))
  let g (i : Fin W.p) := A.view F (W.P (rot (grid i)*z))
  have hm : 0 < W.p := lt_of_le_of_lt (Nat.zero_le _) W.more
  have h (i : Fin W.p) : |f i - g i| ≤ ε := by
    have hr := mem_iInter₂.mp (hs _ (raw_approx W (rot (grid i)*z))).2 F hF
    change |F (A.paint (raw W (rot (grid i)*z))) -
      A.view F (W.P (run W.p (rot (grid i)*z) 0))| < ε at hr
    rw [show run W.p (rot (grid i)*z) 0 = rot (grid i)*z by simp [run]] at hr
    change |F (A.paint (σ i.val (raw W z))) - g i| ≤ ε
    rw [raw_step,natCast_zsmul]
    exact hr.le
  have ht' : |mean g - center A F| < δ := W.average _ (hl _ hF) z
  change |mean f - center A F| < 2*ε
  exact (abs_sub_le _ (mean g) _).trans_lt (by linarith [mean_close hm f g h])

end Katznelson.ZeroCase
end
