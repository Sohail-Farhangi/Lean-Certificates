module

public import NilBohr.HirschChain
public import Mathlib.GroupTheory.Schreier
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Infinite cyclic quotients

An elementary proof via induction on the cyclic series in the abelian
case. For nilpotent groups we use induction after dividing by the center.
When the center has finite index, transfer extends a nontrivial character
of the center to the whole group.
-/

@[expose] public section
noncomputable section
namespace NilBohr.Hirsch

open Function Subgroup

variable {G H : Type} [Group G] [Group H]

theorem of_nontrivial_map (f : G →* Multiplicative ℤ) {x : G} (hx : f x ≠ 1) :
    ∃ p : G →* Multiplicative ℤ, Surjective p := by
  have hne : f.range ≠ ⊥ := by
    intro he
    have h : f x ∈ f.range := ⟨x,rfl⟩
    rw [he, mem_bot] at h
    exact hx h
  have : Infinite f.range := IsCyclic.infinite_of_ne_bot hne
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic f.range)
  let e := (intEquivOfZPowersEqTop g hg).symm
  exact ⟨e.toMonoidHom.comp f.rangeRestrict, e.surjective.comp f.rangeRestrict_surjective⟩

/-- A finite-index subgroup with an infinite cyclic quotient yields
one for the parent group if the transfer is a positive power on it. -/
theorem extend {N : Subgroup G} (f : G →* N) (n : ℕ) (hn : 0 < n)
    (h : ∀ y : N, f (y : G) = y ^ n) (p : N →* Multiplicative ℤ) (hp : Surjective p) :
    ∃ q : G →* Multiplicative ℤ, Surjective q := by
  obtain ⟨y,hy⟩ := hp (Multiplicative.ofAdd (1 : ℤ))
  refine of_nontrivial_map (p.comp f) (x := y.val) ?_
  rw [MonoidHom.comp_apply,h,map_pow,hy]
  exact fun he => (show Multiplicative.ofAdd (1 : ℤ) ≠ 1 by decide)
    ((pow_eq_one_iff_left hn.ne').mp he)

theorem of_cyclic_image (f : G →* H) {y : H} (hf : f.range = zpowers y)
    [Infinite f.range] : ∃ p : G →* Multiplicative ℤ, Surjective p := by
  have hcyc : IsCyclic f.range := by rw [hf]; infer_instance
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
  let e := (intEquivOfZPowersEqTop g hg).symm
  exact ⟨e.toMonoidHom.comp f.rangeRestrict,e.surjective.comp f.rangeRestrict_surjective⟩

private theorem abelian_chain {G : Type} [CommGroup G] {K : Subgroup G}
    {l : Layers G} (h : Chain K l) (hi : Infinite K) :
    ∃ p : K →* Multiplicative ℤ, Surjective p := by
  induction h with
  | bot => exact False.elim (not_finite (↥(⊥ : Subgroup G)))
  | @step N l h hn x ih =>
    let B := zpowers x ⊔ N
    let q := QuotientGroup.mk' N
    let f := q.comp B.subtype
    have hr : f.range = zpowers (q x) := by
      unfold f B
      rw [MonoidHom.range_comp, Subgroup.range_subtype, Subgroup.map_sup,
        MonoidHom.map_zpowers, (N.map_eq_bot_iff.mpr (show N ≤ q.ker from
          fun y hy => (QuotientGroup.eq_one_iff _).mpr hy)), sup_bot_eq]
    rcases finite_or_infinite f.range with hfin | hinf
    · have hiN : Infinite N := by
        apply (finite_or_infinite _).resolve_left
        intro hf
        have hker : Finite f.ker := by
          let F : f.ker → N := fun z =>
            ⟨z.val.val, (QuotientGroup.eq_one_iff _).mp z.property⟩
          exact Finite.of_injective F (fun _ _ he =>
            Subtype.ext (Subtype.ext (congrArg (fun t : N => (t : G)) he)))
        have : Finite B := (MonoidHom.finite_iff_finite_ker_range f).mpr ⟨hker,hfin⟩
        exact not_finite B
      obtain ⟨p,hp⟩ := ih hiN
      let n := Nat.card f.range
      let g : B →* N := ((powMonoidHom n).comp B.subtype).codRestrict N (by
        intro y
        apply (QuotientGroup.eq_one_iff _).mp
        change f (y ^ n) = 1
        rw [map_pow]
        exact congrArg Subtype.val (pow_card_eq_one' (x := f.rangeRestrict y)))
      obtain ⟨y,hy⟩ := hp (Multiplicative.ofAdd (1 : ℤ))
      let z : B := ⟨y.val, (show N ≤ B from le_sup_right) y.property⟩
      refine of_nontrivial_map (p.comp g) (x := z) ?_
      rw [MonoidHom.comp_apply,show g z = y ^ n from Subtype.ext rfl,map_pow,hy]
      exact fun he => (show Multiplicative.ofAdd (1 : ℤ) ≠ 1 by decide)
        ((pow_eq_one_iff_left (show n ≠ 0 from Nat.card_pos.ne')).mp he)
    · exact of_cyclic_image f hr

theorem abelian (G : Type) [CommGroup G] [Group.FG G] [Infinite G] :
    ∃ p : G →* Multiplicative ℤ, Surjective p := by
  obtain ⟨l,h⟩ := cyclic_refinement G
  let e : G ≃* (⊤ : Subgroup G) := Subgroup.topEquiv.symm
  obtain ⟨p,hp⟩ := abelian_chain h (e.toEquiv.infinite_iff.mp inferInstance)
  exact ⟨p.comp e.toMonoidHom, hp.comp e.surjective⟩

open scoped IsMulCommutative in
theorem surjection (Γ : Type) [Group Γ] [Group.FG Γ] [Group.IsNilpotent Γ] [Infinite Γ] :
    ∃ p : Γ →* Multiplicative ℤ, Function.Surjective p := by
  apply Group.nilpotent_center_quotient_ind
    (P := fun G _ _ => ∀ [Group.FG G] [Infinite G],
      ∃ p : G →* Multiplicative ℤ, Surjective p) Γ
  · intro G _ _ _ _
    exact False.elim (not_finite G)
  · intro G _ _ ih _ _
    rcases finite_or_infinite (G ⧸ center G) with hfin | hinf
    · have hidx : (center G).FiniteIndex := finiteIndex_of_finite_quotient
      have hc : Infinite (center G) := by
        apply (finite_or_infinite _).resolve_left
        intro hh
        have : Finite G := (finite_iff_finite_and_finiteIndex _).mpr ⟨hh,hidx⟩
        exact not_finite G
      obtain ⟨p,hp⟩ := abelian (center G)
      exact extend (MonoidHom.transferCenterPow G) (center G).index index_pos
        (fun y => Subtype.ext rfl) p hp
    · obtain ⟨p,hp⟩ := ih
      exact ⟨p.comp (QuotientGroup.mk' _), hp.comp (QuotientGroup.mk'_surjective _)⟩

end NilBohr.Hirsch
