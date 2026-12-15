module

public import NilBohr.HKMNilpotence
public import Mathlib.Topology.Algebra.Group.Neighborhood

/-!
# Projection of translations to the next lower order

This is an open homomorphism for Lie fibers. The kernel may be larger
than the vertical group globally.
-/

@[expose] public section

namespace NilBohr.HKM

open Set Function FiberRecurrence Face Topology Filter TopologicalSpace Motions

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {d m : ℕ}
    {T : X ≃ₜ X} {H : FiniteOrder T d} {R : Y ≃ₜ Y} {π : X → Y}

namespace TopFactor

variable (P : TopFactor H R π)

/-- The descended action of g on Y. -/
noncomputable def downFun (P : TopFactor H R π) (g : Motions H) (y : Y) : Y :=
  π (g (surjInv P.onto y))

omit [CompactSpace Y] [T2Space Y] [Nonempty X] in
theorem downFun_eq (g : Motions H) (x : X) : P.downFun g (π x) = π (g x) := by
  obtain ⟨a,ha⟩ := P.fiber (surjInv_eq P.onto (π x))
  rw [downFun,← ha,g.test.vertical,P.act_proj]

omit [Nonempty X] [CompactSpace Y] in
theorem downFun_cont (g : Motions H) : Continuous (P.downFun g) := by
  rw [(P.isOpenMap.isQuotientMap P.cont P.onto).continuous_iff]
  rw [show P.downFun g ∘ π = π ∘ g from funext (P.downFun_eq g)]
  exact P.cont.comp g.cont

omit [Nonempty X] [CompactSpace Y] [T2Space Y] in
theorem downFun_inv (g : Motions H) : LeftInverse (P.downFun g⁻¹) (P.downFun g) := by
  intro y
  obtain ⟨x,rfl⟩ := P.onto y
  rw [P.downFun_eq,P.downFun_eq,inv_apply_apply]

omit [Nonempty X] [CompactSpace Y] in
theorem downFun_test (g : Motions H) (n : ℕ) : ShortTest R n (P.downFun g) := by
  intro v hv
  obtain ⟨u,hu,hπ⟩ := lift_cube P.toFactorMap _ hv
  have hh := project_cube P.toFactorMap _ ((adjacent_iff _ _ _).mp (g.test.all H n _ hu))
  have he : π ∘ stack u (g ∘ u) = stack v (P.downFun g ∘ v) := by
    funext s
    by_cases hs : 0 ∈ s <;> simp [stack,hs,← hπ,P.downFun_eq]
  rwa [he,← adjacent_iff] at hh

noncomputable def project (P : TopFactor H R π) (J : FiniteOrder R m) :
    Motions H →* Motions J where
  toFun g :=
    let h : Y ≃ₜ Y := {
      toFun := P.downFun g
      invFun := P.downFun g⁻¹
      left_inv := P.downFun_inv g
      right_inv := by simpa [RightInverse] using P.downFun_inv g⁻¹
      continuous_toFun := P.downFun_cont g
      continuous_invFun := P.downFun_cont g⁻¹
    }
    ofHomeo J h (P.downFun_test g m) (P.downFun_test g⁻¹ m)
  map_one' := Motions.ext fun y => by
    obtain ⟨x,rfl⟩ := P.onto y
    exact P.downFun_eq 1 x
  map_mul' := fun g h => Motions.ext fun y => by
    obtain ⟨x,rfl⟩ := P.onto y
    change P.downFun (g*h) (π x) = P.downFun g (P.downFun h (π x))
    rw [P.downFun_eq,P.downFun_eq,P.downFun_eq,Motions.mul_apply]

variable (J : FiniteOrder R m)

omit [Nonempty X] in
theorem project_apply (g : Motions H) (x : X) : P.project J g (π x) = π (g x) :=
  P.downFun_eq g x

omit [Nonempty X] in
theorem project_cont : Continuous (P.project J) := by
  apply continuous_of_action
  have hq : IsOpenQuotientMap π := ⟨P.onto,P.cont,P.isOpenMap⟩
  have hid : IsOpenQuotientMap (id : Motions H → Motions H) :=
    ⟨surjective_id,continuous_id,IsOpenMap.id⟩
  apply (hid.prodMap hq).continuous_comp_iff.mp
  have he : (fun p : Motions H × Y => P.project J p.1 p.2) ∘ Prod.map id π =
      fun p : Motions H × X => π (p.1 p.2) := funext fun _ => P.project_apply J _ _
  rw [he]
  exact P.cont.comp eval_cont

theorem project_central (a : Multiplicative (FiberGroup H)) :
    P.project J (central H a) = 1 := by
  apply Motions.ext
  intro y
  obtain ⟨x,rfl⟩ := P.onto y
  rw [P.project_apply,central_apply,P.act_proj,Motions.one_apply]

theorem project_open {ι : Type} [Fintype ι] (L : LocalChart (FiberGroup H) ι) :
    IsOpenMap (P.project J) := by
  apply IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr
  intro U hU
  change (P.project J) ⁻¹' U ∈ 𝓝 (1 : Motions H) at hU
  rw [embedding.nhds_eq_comap,mem_comap] at hU
  obtain ⟨D,hD,hs⟩ := hU
  obtain ⟨V,hV,h⟩ := P.open_projection L D hD
  refine mem_of_superset ((embedding (H := J)).continuous.continuousAt.preimage_mem_nhds hV) ?_
  intro g hg
  obtain ⟨ψ,hψ,ht,he⟩ := h g.homeo hg (g.test.all J d) ((g⁻¹).test.all J d)
  have hi : ShortTest T d ψ.symm := by
    have h' : Translation (dynamical T H.minimal d H.order) ψ.symm := by
      intro k
      have he : (ψ.symm ^ k : X ≃ₜ X) = ψ ^ (-k) := by
        rw [zpow_neg,← inv_zpow]
        rfl
      rw [he]
      exact ht (-k)
    exact short_of_translation H h' d
  let f := ofHomeo H ψ (short_of_translation H ht d) hi
  have heq : P.project J f = g := by
    apply Motions.ext
    intro y
    obtain ⟨x,rfl⟩ := P.onto y
    rw [P.project_apply]
    exact he x
  exact heq ▸ (show P.project J f ∈ U from hs (show f ∈ toMap ⁻¹' D from hψ))

end TopFactor

end NilBohr.HKM
