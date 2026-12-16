module
public import Katznelson.Quotients
public import NilBohr.AlweissTowerDefs

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems.Components

open NilBohr.Alweiss
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H J : Subgroup G} {φ : G →* G} {u : G}

/-- It suffices that the coordinate commute with the smaller
subgroup modulo that subgroup, not with all translations. -/
theorem circle_step (hle : J ≤ H) (σ : Multiplicative ℝ →* G)
    (hc : Continuous σ) (hl : σ (ofAdd 1) ∈ J)
    (hn : ∀ t x, x ∈ J → (σ t)⁻¹ * x * σ t ∈ J)
    (hf : ∀ t, (σ t)⁻¹ * φ (σ t) ∈ J)
    (ht : ∀ x, x ∈ H → ∃ t, (σ t)⁻¹ * x ∈ J)
    {T : (G ⧸ J) ≃ₜ (G ⧸ J)} {S : (G ⧸ H) ≃ₜ (G ⧸ H)}
    (hT : ∀ x : G, T x = (↑(u * φ x) : G ⧸ J))
    (hS : ∀ x : G, S x = (↑(u * φ x) : G ⧸ H)) :
    CircleStep _ _ T S := by
  let P : G → G ⧸ J := QuotientGroup.mk
  let C : ℝ → UnitAddCircle := fun t => t
  have he (t r : ℝ) (x y : G) (hc' : C t = C r) (hp : P x = P y) :
      P (x*σ (ofAdd t)) = P (y*σ (ofAdd r)) := by
    trans P (y*σ (ofAdd t))
    · apply QuotientGroup.eq.mpr
      rw [mul_inv_rev, mul_assoc,← mul_assoc x⁻¹, ← mul_assoc]
      exact hn _ _ (QuotientGroup.eq.mp hp)
    apply QuotientGroup.eq.mpr
    have hz : (↑(r-t) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub]; exact sub_eq_zero.mpr hc'.symm
    obtain ⟨n,h⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hz
    have hw : (ofAdd t)⁻¹ * ofAdd r = (ofAdd (1:ℝ)) ^ n := by
      apply toAdd.injective
      simp only [toAdd_mul,toAdd_inv,toAdd_ofAdd,toAdd_zpow]
      rw [h]
      abel
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← map_inv, ← map_mul, hw,map_zpow]
    exact J.zpow_mem hl n
  have hs : Surjective C := QuotientAddGroup.mk_surjective
  have hp : Surjective P := QuotientGroup.mk_surjective
  choose a ha using hs
  choose b hb using hp
  have hs : Surjective C := QuotientAddGroup.mk_surjective
  have hp : Surjective P := QuotientGroup.mk_surjective
  let τ (t : UnitAddCircle) (x : G ⧸ J) := P (b x * σ (ofAdd (a t)))
  have rule (t : ℝ) (x : G) : τ (C t) (P x) = P (x * σ (ofAdd t)) :=
    he _ _ _ _ (ha _) (hb _)
  have hm (x y : G) (h : x⁻¹*y ∈ J) : (id x)⁻¹ * id y ∈ H := hle h
  let p := cosets id hm
  have pval (x : G) : p (P x) = (x : G ⧸ H) := rfl
  refine ⟨p,τ,cosets_cont id hm continuous_id,?_,?_,?_,?_,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := hp y
    exact (congrArg p (hT x)).trans (hS x).symm
  · have hq : Topology.IsQuotientMap (Prod.map C P) :=
      IsOpenMap.isQuotientMap
        (IsOpenMap.prodMap QuotientAddGroup.isOpenMap_coe QuotientGroup.isOpenMap_coe)
        (Continuous.prodMap QuotientAddGroup.continuous_mk QuotientGroup.continuous_mk)
        (hs.prodMap hp)
    apply hq.continuous_iff.mpr
    have hcomp : uncurry τ ∘ Prod.map C P =
        fun z : ℝ × G => P (z.2 * σ (ofAdd z.1)) := funext fun z => rule z.1 z.2
    rw [hcomp]
    exact QuotientGroup.continuous_mk.comp
      (continuous_snd.mul (hc.comp (continuous_ofAdd.comp continuous_fst)))
  · intro y
    obtain ⟨x,rfl⟩ := hp y
    simpa only [C,AddCircle.coe_zero,ofAdd_zero,map_one,mul_one] using rule 0 x
  · intro s t y
    obtain ⟨v,rfl⟩ := hs s
    obtain ⟨w,rfl⟩ := hs t
    obtain ⟨x,rfl⟩ := hp y
    rw [show C v + C w = C (w+v) by simp [C,add_comm],rule w x,rule v,rule (w+v),mul_assoc,← map_mul]
    rfl
  · intro s y
    obtain ⟨v,rfl⟩ := hs s
    obtain ⟨x,rfl⟩ := hp y
    have htx (z : G) : T (P z) = P (u*φ z) := hT z
    rw [htx,rule,rule,htx,map_mul,← mul_assoc]
    apply QuotientGroup.eq.mpr
    rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]
    exact hf _
  · intro x y hxy
    obtain ⟨v,rfl⟩ := hp x
    obtain ⟨w,rfl⟩ := hp y
    rw [pval,pval,QuotientGroup.eq] at hxy
    obtain ⟨t,he⟩ := ht _ hxy
    refine ⟨C t.toAdd,?_⟩
    rw [rule,ofAdd_toAdd]
    apply QuotientGroup.eq.mpr
    rw [mul_inv_rev,mul_assoc]
    exact he

end Katznelson.Flag
end
