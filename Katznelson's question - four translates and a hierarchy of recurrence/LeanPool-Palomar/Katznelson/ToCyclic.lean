module
public import Katznelson.Board

/-! Passing from the elementary moves to the finite cyclic group. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset Spin

theorem of_generic {G : Type} [AddCommGroup G] {d m : ℕ} {η δ : ℝ}
    (hs : 2 ≤ Nat.card G) (hc : IsAddCyclic G) (E : Set G) (f : G → Spin)
    (hz : 0 ∉ E) (he : Passes d η E)
    (hf : ∀ e ∈ E, ∀ x, dist (f (x+e)) (rot (root m) * f x) < δ) :
    FiniteInput m d η δ := by
  let π := zmodAddCyclicAddEquiv hc
  refine ⟨_,hs,π ⁻¹' E,f ∘ π,?_,?_,?_⟩
  · simpa using hz
  · intro γ
    obtain ⟨e,he',ht⟩ := he (γ.comp π.symm.toAddMonoidHom)
    exact ⟨π.symm e,by simpa using he',ht⟩
  intro e he' x
  simp only [Function.comp_apply,map_add]
  exact hf _ he' _

theorem input_of_available {m d : ℕ} {η δ : ℝ}
    (ha : Available m) (hη : 0 < η) (hδ : 0 < δ) :
    FiniteInput m d η δ := by
  obtain ⟨L,hL⟩ := steps_pass d hη
  let κ := δ / ((L:ℝ)+2)
  have hk : 0 < κ := by unfold κ; positivity
  obtain ⟨r,hr⟩ := ha κ hk
  obtain ⟨n,hn,hpass⟩ := hL r
  obtain ⟨B⟩ := hr n hn
  refine of_generic B.size B.cyc _ B.f ?_ (hpass B.v B.w) ?_
  · rintro ⟨p,T,u,_,_,h⟩
    exact B.nz p (congrArg Prod.snd h.symm)
  rintro _ ⟨p,T,u,hT,hu,rfl⟩ x
  have heq : (B.v p.lead,p.delta B.w) + (-u,0) = (B.v p.lead-u,p.delta B.w) :=
    Prod.ext (sub_eq_add_neg _ _).symm (add_zero _)
  have h₁ := B.small.bound T (x+(B.v p.lead,p.delta B.w)) (-u) ((supported B.D T).neg_mem hu)
  rw [add_assoc,heq] at h₁
  apply (dist_triangle _ _ _).trans_lt
  apply (add_le_add h₁ (B.main p x)).trans_lt
  have he : κ * ((L:ℝ)+2) = δ := div_mul_cancel₀ _ (by positivity)
  have ht : (T.card:ℝ) * κ ≤ L * κ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hT) hk.le
  linarith

end Katznelson.FiniteRotation
end
