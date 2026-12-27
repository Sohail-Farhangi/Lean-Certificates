module
public import Revision.Upgrade
public import Katznelson.Minimal

/-! Closed tubes of pseudo-orbits, and their compactness at tolerance zero. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory
open Sampler


abbrev Ω := ℤ → Spin
abbrev σ : System Ω := System.shift Spin

def run (q : ℕ) (z : Spin) : Ω := fun i => rot (i • root q) * z

theorem run_cont (q : ℕ) : Continuous (run q) :=
  continuous_pi fun _ => continuous_const.mul continuous_id

theorem run_shift (q : ℕ) (i : ℤ) (z : Spin) :
    σ i (run q z) = run q (rot (i • root q)*z) := by
  funext j
  change rot ((j+i) • root q) * z = _
  rw [add_smul,rot_add,mul_assoc]
  rfl

def approxRun (q : ℕ) (ε : ℝ) (x : Ω) :=
  ∀ i : ℤ, dist (x (i+1)) (rot (root q) * x i) ≤ ε

theorem exact_run {q : ℕ} {x : Ω} (hx : approxRun q 0 x) : x = run q (x 0) := by
  have h (i : ℤ) := dist_le_zero.mp (hx i)
  have hg (i : ℤ) : run q (x 0) (i+1) = rot (root q) * run q (x 0) i := by
    simp only [run,add_smul,one_smul,add_comm (i • root q),rot_add,mul_assoc]
  funext i
  induction i using Int.induction_on with
  | zero => simp [run]
  | succ i ih => rw [h,ih,hg]
  | pred i ih =>
    apply mul_left_cancel (a:=rot (root q))
    rw [← h,← hg,sub_add_cancel,ih]

theorem tube {q : ℕ} {U : Set Ω} (ho : IsOpen U) (hin : ∀ z, run q z ∈ U) :
    ∃ δ > 0, ∀ x, approxRun q δ x → x ∈ U := by
  let S := {p : ℝ × Ω | approxRun q p.1 p.2} ∩ Prod.snd ⁻¹' Uᶜ
  have hs : IsClosed S := by
    refine IsClosed.inter ?_ (ho.isClosed_compl.preimage continuous_snd)
    simp only [approxRun,ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le
      (((continuous_apply _).comp continuous_snd).dist
        (continuous_const.mul ((continuous_apply _).comp continuous_snd))) continuous_fst
  have h0 : (0 : ℝ) ∉ Prod.fst '' S := by
    rintro ⟨⟨t,x⟩,⟨ha,hb⟩,rfl⟩
    change x ∉ U at hb
    have hx : x = run q (x 0) := exact_run ha
    exact hb (by rw [hx]; exact hin _)
  have hv : (Prod.fst '' S)ᶜ ∈ 𝓝[>] (0:ℝ) :=
    mem_nhdsWithin_of_mem_nhds ((isClosedMap_fst_of_compactSpace _ hs).isOpen_compl.mem_nhds h0)
  have hne : (Set.Ioi 0 ∩ (Prod.fst '' S)ᶜ).Nonempty :=
    Filter.nonempty_of_mem (inter_mem self_mem_nhdsWithin hv)
  obtain ⟨δ,hd,hδ⟩ := hne
  exact ⟨δ,hd,fun x hx => Classical.byContradiction fun h => hδ ⟨(δ,x),⟨hx,h⟩,rfl⟩⟩

end Katznelson.ZeroCase
end
