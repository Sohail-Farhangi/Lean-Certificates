module
public import Revision.XGFinite
public import Katznelson.RealWord

/-! A continuous word with the geometric tests. The optional arithmetic test list in RealWord is empty; the full geometric requirement is Both. -/
@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Function Multiplicative NilBohr NilBohr.NilSystems NilBohr.NilSystems.Components NilBohr.Alweiss
open scoped Topology Manifold ContDiff
open FiniteRotation Spin
open Tower

theorem joint_word (M : Test) {T b : ℕ} (hT : 0 < T) (hb : 2 ≤ b) (j : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ W : RealWord T b 0 δ ε, Both M W.S j ε ∧ ∀ d ∈ W.S, M.q * T ∣ d := by
  obtain ⟨A⟩ := torus_rotations hb (Module.finrank ℝ M.M.E+j) hδ
  obtain ⟨ρ,hρ,hcont⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous A.cont) δ hδ
  have ht : 0 < (T:ℝ) := by positivity
  obtain ⟨θ,hθ,h⟩ := near_zero (show 0 < ρ/T/2 by positivity) A.N
  obtain ⟨S,B,hs,hitsB⟩ := finite_both M A hT h hε
  have ha : ‖θ‖ < ρ/T := hθ.trans_lt (half_lt_self (by positivity))
  obtain ⟨Q,hQ,hdiv,a,ha',hz,hits⟩ := close_grid θ A.op (S := S) (B := B)
    (fun d hd => (hs d hd).2.2) ha hT
  obtain ⟨w,hw⟩ := drop_onto a
  let p : ℝ →+ (Fin A.N → Katznelson.Torus) :=
    { toFun := fun t => dropT (t • w)
      map_zero' := by ext; simp [dropT]
      map_add' := fun t r => by rw [add_smul,drop_add] }
  have hp : Continuous p := by
    apply continuous_pi
    intro i
    exact QuotientAddGroup.continuous_mk.comp (continuous_id.mul (continuous_const (y := w i)))
  have h1 : p 1 = a := by change dropT ((1:ℝ) • w) = a; rwa [one_smul]
  have ht' (z : ℤ) : p z = z • a := by rw [← h1,← map_zsmul]; simp
  refine ⟨⟨Q,by omega,hdiv,S,fun _ h₁ h₂ => False.elim (h₁.not_ge h₂),?_,fun t => A.f (p t),A.cont.comp hp,?_,?_,?_⟩,hitsB,fun d hd => (hs d hd).2.1⟩
  · intro d hd
    obtain ⟨hd₀,hd₁,hd₂,_⟩ := hs d hd
    exact ⟨hd₀,(dvd_mul_left T M.q).trans hd₁, hd₂.trans_lt hQ⟩
  · intro x
    simp only [map_add,show p ↑Q = 0 by simpa using (ht' Q).trans hz,add_zero]
  · intro x t hle
    apply hcont
    rw [map_add,ht',dist_eq_norm,add_sub_cancel_left]
    have hbound := norm_zsmul_le t a
    rw [Int.norm_eq_abs] at hbound
    exact hbound.trans_lt ((mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans_lt
      (by rw [mul_comm]; exact (lt_div_iff₀ ht).mp ha'))
  intro x d hd
  simp only [map_add,show p ↑d = d • a by simpa using ht' d]
  exact (A.act _ (hits d hd) _).trans_lt (half_lt_self hδ)



end Katznelson.Flag
end
