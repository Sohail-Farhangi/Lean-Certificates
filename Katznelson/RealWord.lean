module
public import Katznelson.GridApprox
public import Katznelson.FreePhases
public import Katznelson.MultipleHits

@[expose] public section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin NilBohr.Alweiss

/-- Finite uniformly hitting family and a periodic word. The divisibility
modulus may be a multiple of the prescribed slow-motion interval. -/
structure RealWord (T b k : ℕ) (δ ε : ℝ) where
  N : ℕ
  pos : 0 < N
  divides : T ∣ N
  S : Set ℕ
  hits : HitsAt S k ε
  legal : ∀ d ∈ S, T < d ∧ T ∣ d ∧ d < N
  z : ℝ → Spin
  cont : Continuous z
  per : Function.Periodic z N
  slow : ∀ (x : ℝ) (t : ℤ), |(t:ℝ)| ≤ T → dist (z (x+t)) (z x) < δ
  act : ∀ x : ℝ, ∀ d ∈ S, dist (z (x+(d:ℝ))) (rot (root b)*z x) < δ

theorem real_word {T b : ℕ} (hT : 0 < T) (hb : 2 ≤ b) (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) : Nonempty (RealWord T b k δ ε) := by
  obtain ⟨D,hD⟩ := free_phases (k+1)
  obtain ⟨A⟩ := torus_rotations hb D hδ
  obtain ⟨ρ,hρ,hcont⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous A.cont) δ hδ
  have ht : 0 < (T:ℝ) := by positivity
  obtain ⟨θ,hθ,h⟩ := hD A.N (ρ/T/2) (by positivity)
  let W := {d : ℕ | 0 < d ∧ d • θ ∈ A.O}
  let e := min ε (1/((2*T:ℕ):ℝ))
  obtain ⟨B,hB⟩ : ∃ B : ℕ, HitsAt {d | d ∈ W ∧ d ≤ B} (k+1) e := by
    apply hits_bounded
    intro m _ hm P hP
    obtain ⟨L,hL,hw⟩ := h m hm P hP
    exact hw _ A.op (A.hit L hL) e (by unfold e; positivity)
  let S := {d : ℕ | (d ∈ W ∧ d ≤ B) ∧ 2*T ∣ d}
  have hs : HitsAt S k ε := HitsAt.multiples (by positivity : 0 < 2*T) hB
  have ha : ‖θ‖ < ρ/T := hθ.trans_lt (half_lt_self (by positivity))
  obtain ⟨Q,hQ,hdiv,a,ha',hz,hits⟩ := close_grid θ A.op (S := S) (B := B)
    (fun _ hd => ⟨hd.1.2,hd.1.1.2⟩) ha hT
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
  refine ⟨⟨Q,by omega,hdiv,S,hs,?_,fun t => A.f (p t),A.cont.comp hp,?_,?_,?_⟩⟩
  · rintro d ⟨⟨⟨hd,_⟩,hl⟩,hdv⟩
    have := Nat.le_of_dvd hd hdv
    exact ⟨by omega,dvd_trans (dvd_mul_left T 2) hdv,hl.trans_lt hQ⟩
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

end Katznelson.Tower
end
