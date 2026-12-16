module
public import Katznelson.SquareDiff

@[expose] public section
noncomputable section
namespace Katznelson.Steps
open Function Set Filter Topology

theorem quarter_choice : ∃ θ : UnitAddCircle, 1/4 < ‖θ+θ‖ := by
  refine ⟨↑((1:ℝ)/4),?_⟩
  rw [← AddCircle.coe_add,show (1:ℝ)/4+1/4 = 1/2 by ring,AddCircle.norm_half_period_eq]
  norm_num

theorem choose_m {α : ℝ} {θ : UnitAddCircle} {S : Set ℕ}
    (hi : (0,θ) ∈ closure (curve α '' S)) (hθ : 1/4 < ‖θ+θ‖) :
    ∃ m ∈ S, 1/4 < ‖θ+(curve α m).2‖ := by
  let U := {p : UnitAddCircle × UnitAddCircle | (1:ℝ)/4 < ‖θ+p.2‖}
  have ho : IsOpen U := isOpen_lt continuous_const (continuous_const.add continuous_snd).norm
  have hm : (0,θ) ∈ U := hθ
  obtain ⟨z,h₁,m,hc₁,he₁⟩ := mem_closure_iff.mp hi U ho hm
  rw [← he₁] at h₁
  exact ⟨m,hc₁,h₁⟩

theorem choose_n {α : ℝ} {θ : UnitAddCircle} {S : Set ℕ}
    (hi : (0,θ) ∈ closure (curve α '' S)) {m : ℕ} (h₁ : 1/4 < ‖θ+(curve α m).2‖) :
    ∃ n ∈ S, 1/4 < ‖cross α m (curve α n)‖ := by
  let W := {p | (1:ℝ)/4 < ‖cross α m p‖}
  have hmul (k : ℕ) : Continuous (fun p : UnitAddCircle × UnitAddCircle => k • p.1) := by
    induction k with
    | zero => simpa only [zero_smul] using (continuous_const :
        Continuous (fun _ : UnitAddCircle × UnitAddCircle => (0:UnitAddCircle)))
    | succ k hk => simp only [succ_nsmul]; exact hk.add continuous_fst
  have hx : Continuous (cross α m) :=
    (continuous_snd.add continuous_const).sub (hmul m)
  have hw : IsOpen W := isOpen_lt continuous_const hx.norm
  have hθ : (0,θ) ∈ W := by
    change 1/4 < ‖θ+(curve α m).2-m • (0 : UnitAddCircle)‖
    rw [smul_zero,sub_zero]
    exact h₁
  obtain ⟨w,h₂,n,hc₂,he₂⟩ := mem_closure_iff.mp hi W hw hθ
  rw [← he₂] at h₂
  exact ⟨n,hc₂,h₂⟩

theorem square_top {α : ℝ} (ha : Irrational α) : TopRec (band 2 α) := by
  refine (dictionary (band 2 α)).1.mpr ((dictionary (band 2 α)).2.mpr ?_)
  rintro q ⟨c,hc⟩
  obtain ⟨θ,hθ⟩ := quarter_choice
  obtain ⟨i,hi⟩ := color_limit c ha θ
  obtain ⟨m,hc₁,ht⟩ := choose_m hi hθ
  obtain ⟨n,hc₂,h₂⟩ := choose_n hi ht
  have ej : c n = c m := (show c n = i from hc₂).trans (show c m = i from hc₁).symm
  exact difference hc (m := m) (n := n) ej h₂

end Katznelson.Steps
end
