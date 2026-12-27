module
public import Revision.Sleeve

/-! The upper edge carries an equidistributed sampling grid at every phase. -/
@[expose] public section
noncomputable section
namespace Katznelson.Sampler
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory


open Spacer (arc landing many closed_arc)

theorem cylinder {δ α : ℝ} (hd : 0 < δ) (ha : 0 < α) :
    ∃ (m : ℕ) (r : Time × Torus → Spin), 2 ≤ m ∧ Continuous r ∧
      (∀ u, r (0,u) = 1) ∧ ∀ t, Coupled law (fun l : Fin m => r (1,t + l.val • root m)) δ α := by
  classical
  obtain ⟨k,⟨C⟩⟩ := cells (G:=Spin) hd
  obtain ⟨γ,hγ,hγ'⟩ := exists_between (show max 0 (1-α) < 1 by
    rw [max_lt_iff]; constructor <;> linarith)
  obtain ⟨hγ,hga⟩ := max_lt_iff.mp hγ
  obtain ⟨ε,p,hε,hsep⟩ := dwell C hγ hγ'
  let B (i : Fin k) := arc (p i) (p i + γ*C.weight i + ε)
  let A (i : Fin k) := ({1} : Set Time) ×ˢ B i
  have hd' : Pairwise (Function.onFun Disjoint A) := fun i j hn =>
    Set.disjoint_left.mpr fun _ ha hb => Set.disjoint_left.mp (hsep hn) ha.2 hb.2
  obtain ⟨r,hr,h0,he⟩ := Sampler.interpolate A
    (fun _ => isClosed_singleton.prod (closed_arc _ _)) hd' C.point (fun _ _ h => h.1)
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1 (1/ε))
  obtain ⟨hm,hm'⟩ := max_lt_iff.mp hm
  have hm₂ : 2 ≤ m := by exact_mod_cast hm
  have hs : 1/(m:ℝ) < ε := (div_lt_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ (by positivity)).mp hm')
  refine ⟨m,r,hm₂,hr,h0,fun t => ?_⟩
  have hg (i : Fin k) : (m:ℝ)*(γ*C.weight i) < (landing m t (B i)).card := by
    have hw : C.weight i ≤ 1 :=
      (single_le_sum (f := C.weight) (fun _ _ => measureReal_nonneg)
        (mem_univ i)).trans C.weights.le
    exact many (by omega) t (mul_nonneg hγ.le measureReal_nonneg)
      ((mul_le_of_le_one_right hγ.le hw).trans_lt hγ')
      (add_le_add_right hs.le _)
  have hp (i : Fin k) : 0 < (landing m t (B i)).card := by
    have h : (0:ℝ) ≤ m*(γ*C.weight i) :=
      mul_nonneg (by positivity) (mul_nonneg hγ.le measureReal_nonneg)
    exact_mod_cast (h.trans_lt (hg i))
  let S : C.Slots γ (fun l : Fin m => r (1,t+l.val • root m)) :=
    ⟨by omega,hγ,fun i => landing m t (B i),hp,
      fun i j h => disjoint_left.mpr (fun _ hi hj => Set.disjoint_left.mp (hsep h)
        (mem_filter.mp hi).2 (mem_filter.mp hj).2),
      fun i => by rw [mul_assoc]; exact (hg i).le,
      fun i l hl => he i _ ⟨rfl,(mem_filter.mp hl).2⟩⟩
  exact S.coupled (by linarith)

end Katznelson.Sampler
end
