module
public import Katznelson.NilWord
public import Katznelson.SimpleTests
public import Katznelson.Chosen

@[expose] public section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin Filter Topology NilBohr NilBohr.Alweiss

theorem extension_hits (A : Frame) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Extension k ε A, HitsAt {d | (d:ℤ) ∈ E.V.S} (k+1) ε := by
  obtain ⟨P⟩ := fusion A.order
  obtain ⟨δ,hδ,hm⟩ := A.modulus P k hε
  obtain ⟨W⟩ := word_exists A.pos P.order (k+1) hδ hε
  let V : Wave A.T P.s k δ ε := {
    N := W.N
    pos := W.pos
    divides := W.divides
    S := (fun d : ℕ => (d:ℤ)) '' W.S
    tests := hit_simple W.hits
    z := W.z
    per := W.per
    slow := W.slow
    act := by rintro x _ ⟨d,hd,rfl⟩; exact W.act x d hd
    legal := by
      rintro _ ⟨d,hd,rfl⟩
      obtain ⟨h,h₁,h₂⟩ := W.legal d hd
      dsimp only
      refine ⟨by omega,Int.natCast_dvd_natCast.mpr h₁,?_⟩
      rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
      exact_mod_cast h₂ }
  obtain ⟨H⟩ := tempo V.pos hδ hε
  refine ⟨⟨P,δ,hδ,hm,V,H⟩,fun m h₀ h₁ Q hQ => ?_⟩
  obtain ⟨d,hd,hh⟩ := W.hits m h₀ h₁ Q hQ
  exact ⟨d,⟨d,hd,rfl⟩,hh⟩

def Saturated (C : Chain) :=
  ∀ k : ℕ, HitsAt {d | (d:ℤ) ∈ (C.E k).V.S} (k+1) (C.cost k)

theorem chain_saturated : ∃ C : Chain, Saturated C := by
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hopf_cont)
    (1/16) (by norm_num)
  let r (k : ℕ) := δ/2 * (1/2:ℝ)^k
  have hp (k : ℕ) : 0 < r k := by unfold r; positivity
  have hm : StrictAnti r := strictAnti_nat_of_succ_lt fun k => by
    have : r (k+1) = r k*(1/2) := by unfold r; rw [pow_succ,mul_assoc]
    rw [this]
    linarith [hp k]
  have hs : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (δ/2)
  choose L hL using fun k (B : Frame) => extension_hits B k (sub_pos.mpr (hm (Nat.lt_succ_self k)))
  let A : ℕ → Frame := Nat.rec Frame.start fun k B => (L k B).next
  refine ⟨⟨r,hp,hm,hs,fun u v h j => ?_,A,rfl,fun k => L k (A k),fun _ => rfl⟩, fun k => hL k (A k)⟩
  have hd' : r 0 < δ := by simp [r,hd]
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist _ _ _).trans (hu (h.trans_lt hd')).le

theorem Saturated.nil {C : Chain} (h : Saturated C) : NilBohrRecurrent C.chosen := by
  intro m hm Q ε hε
  let b := max m (Finset.univ.sup fun i => complexity (Q i))
  obtain ⟨k,hk,he⟩ := C.small_above b hε
  have hmk := (le_max_left m _).trans hk
  have hv (i : Fin m) : complexity (Q i) ≤ k+1 :=
    (Finset.le_sup (f := fun j => complexity (Q j)) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans (hk.trans (Nat.le_succ _)))
  obtain ⟨d,hd,ht⟩ := h k m hm (hmk.trans (Nat.le_succ _)) Q hv
  have hr : d ∈ C.chosen := ⟨k,d,hd,by simp⟩
  exact ⟨d,Nat.pos_of_ne_zero (by rintro rfl; exact C.zero_out hr),hr,
    fun i => (ht i).trans_le (by linarith [C.cost_le k])⟩

end Katznelson.Tower
end
