module
public import Katznelson.ListFree
public import Katznelson.RouteRead

/-! The finite averaging criterion of Section 12, for the actual coloring, every continuous observable, every integer translate and all sufficiently high cutoffs. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists Limit Filter Topology
open scoped Tower.Chain ENNReal

attribute [local instance] streamTop

variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A)

def toll (f : Stream V → ℝ) (B : ℝ) (t : ℕ) :=
  Panel.err f B t + 2*(2*B)/((t:ℝ)+1)

theorem uniform_error {f : Stream V → ℝ} {B : ℝ}
    (hf : Continuous f) (hb : ∀ x, |f x| ≤ B) (hp : 0 ≤ B) (t : ℕ) :
    Envelope (move V) (display ((layout A).print P h)) (Panel.residual P h f t) (toll f B t) := by
  refine ⟨(t+1) * (deck A).D A (t+1),Nat.mul_pos (Nat.succ_pos _) ((deck A).pos ..),?_⟩
  filter_upwards [eventually_gt_atTop t] with n hn
  intro a
  have ha := unaligned ((deck A).pos A (t+1)) (aligned_error P h hf hb hp hn)
    (fun _ => Panel.residual_bound P h hb hp _ _) (Nat.succ_pos t) a
  rw [Nat.cast_succ] at ha
  simp only [avg,← System.add]
  exact ha

theorem moments (f : Stream V → ℝ) (hf : Continuous f) :
    Nonempty (Moment (display ((layout A).print P h)) f) := by
  obtain ⟨B,hp,hb⟩ := bounded_test hf
  refine ⟨⟨Panel.predict P h f,Panel.predict_cont P h f,B,Panel.predict_bound P h hb hp,
    toll f B,?_,uniform_error P h hf hb hp⟩⟩
  unfold toll
  simpa [div_eq_mul_inv] using (Panel.err_zero (B:=B) hf).add
    ((tendsto_const_nhds (x:=2*(2*B))).mul tendsto_one_div_add_atTop_nhds_zero_nat)

end Katznelson.Refresh
end
