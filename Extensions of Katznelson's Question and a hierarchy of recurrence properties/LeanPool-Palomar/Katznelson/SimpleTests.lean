module
public import Katznelson.MultipleHits
public import Katznelson.Wave
public import Katznelson.Character

@[expose] public section
noncomputable section
namespace Katznelson.Tower
open NilBohr NilBohr.Alweiss

theorem hit_simple {S : Set ℕ} {k : ℕ} {η : ℝ} (h : HitsAt S (k+1) η) :
    UniformTest k η ((fun d : ℕ => (d:ℤ)) '' S) := by
  intro x
  have ht (i : Fin k) : ∃ a : ℝ, (a : Torus) = x i ∧ |a| ≤ 1 := by
    obtain ⟨u,hu⟩ : ∃ u : ℝ, (u : Torus) = x i := QuotientAddGroup.mk_surjective _
    exact ⟨u-round u,(torus_sub_integer u _).trans hu,(abs_sub_round u).trans (by norm_num)⟩
  choose a ha he using ht
  let Q : Fin (k+1) → SpecialGP := Fin.cons (.atom 0 1 one_pos)
    (fun i => .atom (a i) 1 one_pos)
  have hQ (i) : complexity (Q i) ≤ k+1 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Q,Fin.cons_zero]
      exact (one_coeff (by norm_num)).trans (by omega)
    simp only [Q,Fin.cons_succ]
    exact (one_coeff (he j)).trans (by omega)
  obtain ⟨d,hd,hx⟩ := h (k+1) (by omega) le_rfl Q hQ
  refine ⟨d,⟨d,hd,rfl⟩,fun i => ?_⟩
  rw [← ha i,natCast_zsmul,← AddCircle.coe_nsmul,nsmul_eq_mul,UnitAddCircle.norm_eq]
  simpa [integerDistance,Q,SpecialGP.eval,mul_comm] using hx i.succ

end Katznelson.Tower
end
