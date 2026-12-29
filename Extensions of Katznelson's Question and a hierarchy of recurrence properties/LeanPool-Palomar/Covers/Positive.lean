module
public import Covers.Signal

/-! A positive coefficient identity forces one of the four visits. -/
@[expose] public section
noncomputable section
namespace Katznelson.ShortCover
open Spin
open scoped ComplexConjugate

theorem relation (q : Spin) :
    f (R*(R*q)) + f q - 2*L.re*f (R*q) = (2 + 2*L.re) * B q := by
  have e := congrArg Complex.re (congrArg (fun a : ℂ => a * A q) Leq)
  rw [add_mul,one_mul,sq,mul_assoc,mul_assoc,Complex.add_re,
    ← Complex.ofReal_ofNat,← Complex.ofReal_mul,Complex.mul_re (↑(2*L.re) : ℂ),Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at e
  simp only [f,A_next,B_next]
  linarith

theorem not_all_zero (q : Spin) (h₀ : f q = 0) (h₁ : f (R*q) = 0)
    (h₂ : f (R*(R*q)) = 0) : False := by
  have hn : 2 + 2*L.re ≠ 0 := by
    intro h
    have h₁' : L.re = -1 := by linarith
    have h₂' := congrArg Complex.re Lnorm
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.one_re,h₁'] at h₂'
    nlinarith [sq_pos_of_ne_zero Lnonreal]
  have e := relation q
  rw [h₀,h₁,h₂,zero_add,mul_zero,sub_zero] at e
  have hb := (mul_eq_zero.mp e.symm).resolve_left hn
  apply nonzero q _ hb
  rw [f,hb,add_zero] at h₀
  rw [f,A_next,B_next,hb,neg_zero,add_zero,Complex.mul_re,h₀,mul_zero,zero_sub,neg_eq_zero] at h₁
  exact Complex.ext h₀ ((mul_eq_zero.mp h₁).resolve_left Lnonreal)

theorem visit (q : Spin) :
    0 < max (max (f q) (f (R*q))) (max (f (R*(R*q))) (f (R*(R*(R*q))))) := by
  have e : f q + (1-2*L.re) * (f (R*q)+f (R*(R*q))) + f (R*(R*(R*q))) = 0 := by
    have he := relation (R*q)
    rw [B_next] at he
    linarith [relation q]
  by_contra! h
  obtain ⟨⟨h₀,h₁⟩,h₂,h₃⟩ := by simpa only [max_le_iff] using h
  have k₁ := mul_nonpos_of_nonneg_of_nonpos coeff.le h₁
  have k₂ := mul_nonpos_of_nonneg_of_nonpos coeff.le h₂
  apply not_all_zero q
  · linarith
  · exact le_antisymm h₁ (le_of_mul_le_mul_left (by linarith : (1-2*L.re)*0 ≤ _) coeff)
  · exact le_antisymm h₂ (le_of_mul_le_mul_left (by linarith : (1-2*L.re)*0 ≤ _) coeff)

theorem uniform_visit : ∃ c : ℝ, 0 < c ∧ ∀ q : Spin, ∃ i : Fin 4, c ≤ f (R^i.val*q) := by
  let g (q : Spin) := max (max (f q) (f (R*q))) (max (f (R*(R*q))) (f (R*(R*(R*q)))))
  have hc : Continuous g := by
    have h : Continuous (fun x : Spin => R*x) := continuous_const.mul continuous_id
    exact (f_cont.max (f_cont.comp h)).max
      ((f_cont.comp (h.comp h)).max (f_cont.comp (h.comp (h.comp h))))
  obtain ⟨q,_,hq⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  refine ⟨g q,visit q,fun x => ?_⟩
  have hx : g q ≤ g x := hq (Set.mem_univ x)
  unfold g at hx
  simp only [le_max_iff] at hx
  rcases hx with (a|a)|(a|a)
  · exact ⟨0,by simpa only [show (0:Fin 4).val = 0 by rfl,pow_zero,one_mul] using a⟩
  · exact ⟨1,by simpa only [show (1:Fin 4).val = 1 by rfl,pow_one] using a⟩
  · exact ⟨2,by simpa only [show (2:Fin 4).val = 2 by rfl,sq,mul_assoc] using a⟩
  · exact ⟨3,by simpa only [show (3:Fin 4).val = 3 by rfl,pow_succ,pow_zero,one_mul,mul_assoc] using a⟩

end Katznelson.ShortCover
end
