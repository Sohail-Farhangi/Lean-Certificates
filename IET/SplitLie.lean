module

public import IET.SplitCasimir

/-! # An affine fixed point for the infinitesimal stabilizer

We need only the one-dimensional-quotient case of complete reducibility.
In a minimal subrepresentation surjecting to that quotient, a commuting
operator killing the quotient must be nilpotent (Fitting decomposition).
Apply this first to the centre, then to the Casimir of the remaining
representation.
-/

@[expose] public section
noncomputable section
namespace IET.Split

open Module LinearMap LieAlgebra Filter
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K E F : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E] [AddCommGroup F] [Module K F] [FiniteDimensional K F]
  {L : LieSubalgebra K (End K E)}

omit [CharZero K] [FiniteDimensional K E] [FiniteDimensional K F] in
def restricted (ρ : L →ₗ⁅K⁆ End K F) (U : Submodule K F)
    (hu : ∀ x : L, ∀ u ∈ U, ρ x u ∈ U) : L →ₗ⁅K⁆ End K U where
  toFun x := (ρ x).restrict (hu x)
  map_add' x y := by ext v; exact DFunLike.congr_fun (map_add ρ x y) v.val
  map_smul' c x := by ext v; exact DFunLike.congr_fun (map_smul ρ c x) v.val
  map_lie' {x y} := by ext v; exact DFunLike.congr_fun (ρ.map_lie x y) v.val

omit [CharZero K] [FiniteDimensional K E] in
theorem fitting (ρ : L →ₗ⁅K⁆ End K F) (U W : Submodule K F)
    (hu : ∀ x : L, ∀ u ∈ U, ρ x u ∈ U)
    (hex : ∃ u ∈ U, u ∉ W)
    (hmin : ∀ D : Submodule K F, D ≤ U → (∀ x : L, ∀ v ∈ D, ρ x v ∈ D) →
      (∃ v ∈ D, v ∉ W) → U ≤ D)
    (C : End K U) (hc : ∀ x, Commute C (restricted ρ U hu x))
    (hw : ∀ u, (C u).val ∈ W) : IsNilpotent C := by
  obtain ⟨n,hn,hpos⟩ := (C.eventually_codisjoint_ker_pow_range_pow.and
    (eventually_gt_atTop 0)).exists
  let D := (ker (C^n)).map U.subtype
  have hd : D ≤ U := by rintro _ ⟨v,_,rfl⟩; exact v.property
  have hinv : ∀ x, ∀ u ∈ D, ρ x u ∈ D := by
    rintro x _ ⟨v,hv,rfl⟩
    refine ⟨restricted ρ U hu x v,?_,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← Module.End.mul_apply, ((hc x).pow_left n).eq, Module.End.mul_apply,
      LinearMap.mem_ker.mp hv,map_zero]
  obtain ⟨u,hu',huw⟩ := hex
  have hm : (⟨u,hu'⟩ : U) ∈ ker (C^n) ⊔ LinearMap.range (C^n) := by
    rw [hn.eq_top]; exact Submodule.mem_top
  obtain ⟨v,hv,_,⟨t,rfl⟩,he⟩ := Submodule.mem_sup.mp hm
  have hnw : v.val ∉ W := by
    intro hvw
    have ht : ((C ^ n) t).val ∈ W := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [pow_succ',Module.End.mul_apply]
      exact hw _
    exact huw (show (⟨u,hu'⟩ : U).val ∈ W by rw [← he]; exact W.add_mem hvw ht)
  have hle := hmin D hd hinv ⟨v.val,⟨v,hv,rfl⟩,hnw⟩
  refine ⟨n,LinearMap.ext fun w => ?_⟩
  obtain ⟨t,ht,het⟩ := hle w.property
  exact (show (C^n) w = 0 by rw [← show t = w from Subtype.ext het]; exact ht)

theorem Clean.affine (h : Clean (Algebra.adjoin K (L : Set (End K E))))
    (ρ : L →ₗ⁅K⁆ End K F)
    (hz : ∀ z ∈ center K L, (ρ z).IsSemisimple)
    (W : Submodule K F) (p : F)
    (hw : ∀ x : L, ∀ w ∈ W, ρ x w ∈ W) (hp : ∀ x : L, ρ x p ∈ W) :
    ∃ v : F, v - p ∈ W ∧ ∀ x : L, ρ x v = 0 := by
  by_cases h0 : p ∈ W
  · exact ⟨0, W.sub_mem W.zero_mem h0, fun _ => map_zero _⟩
  let V := Submodule.span K {p} ⊔ W
  have hV : ∀ x, ∀ v ∈ V, ρ x v ∈ W := by
    intro x v hv
    obtain ⟨u,hu,w,hw',rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [map_add,map_smul]
    exact W.add_mem (W.smul_mem a (hp x)) (hw x w hw')
  let P (U : Submodule K F) := U ≤ V ∧ (∀ x, ∀ u ∈ U, ρ x u ∈ U) ∧ ∃ u ∈ U, u ∉ W
  have hpV : p ∈ V := Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
  have hp' : P V := ⟨le_rfl, fun x v hv => Submodule.mem_sup_right (hV x v hv),p,hpV,h0⟩
  obtain ⟨U,⟨huv,hu,hex⟩,hmin⟩ := exists_minimalFor_of_wellFoundedLT P id ⟨V,hp'⟩
  let R := restricted ρ U hu
  have hnil : ∀ C : End K U, (∀ x, Commute C (R x)) →
      (∀ u, (C u).val ∈ W) → IsNilpotent C :=
    fitting ρ U W hu hex (fun _ hd hi he => hmin ⟨le_trans hd huv,hi,he⟩ hd)
  have hr : ∀ x u, (R x u).val ∈ W := fun x u => hV x u.val (huv u.property)
  have hcen : ∀ z ∈ center K L, R z = 0 := by
    intro z hzm
    apply Module.End.eq_zero_of_isNilpotent_isSemisimple
    · refine hnil _ (fun x => ?_) (hr z)
      rw [← self_module_ker_eq_center,LieModule.mem_ker] at hzm
      rw [Commute, SemiconjBy, ← sub_eq_zero, ← Ring.lie_def, ← R.map_lie, hzm, map_zero]
    · exact (hz z hzm).restrict (hu z)
  have := h.surjective R.rangeRestrict R.surjective_rangeRestrict
    (fun z hz' => Subtype.ext (hcen z hz'))
  obtain ⟨C,htr,hc,himg⟩ := casimir R.range
  have hn : IsNilpotent C := by
    apply hnil C (fun x => hc (R.rangeRestrict x))
    apply himg (W.comap U.subtype)
    rintro ⟨_,⟨x,rfl⟩⟩ v
    exact hr x v
  have hr0 : finrank K R.range = 0 := by
    exact_mod_cast htr.symm.trans (isNilpotent_trace_of_isNilpotent hn).eq_zero
  have := Module.finrank_zero_iff.mp hr0
  have he : ∀ x, R x = 0 := fun x =>
    congrArg Subtype.val (Subsingleton.elim (R.rangeRestrict x) 0)
  obtain ⟨u,hum,huw⟩ := hex
  obtain ⟨_,hs,w,hw',heq⟩ := Submodule.mem_sup.mp (huv hum)
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hs
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_smul,zero_add] at heq
    exact huw (heq ▸ hw')
  refine ⟨a⁻¹ • u,?_,?_⟩
  · rw [← heq,smul_add,inv_smul_smul₀ ha,add_sub_cancel_left]
    exact W.smul_mem a⁻¹ hw'
  intro x
  have hkill : ρ x u = 0 := by
    have ha := DFunLike.congr_fun (he x) (⟨u,hum⟩ : U)
    exact congrArg Subtype.val ha
  rw [map_smul,hkill,smul_zero]

end IET.Split
end
