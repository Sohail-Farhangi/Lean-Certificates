module

public import NilBohr.HKMLinearPart
public import NilBohr.HKMLocalChart
public import NilBohr.HKMKernel
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Algebra.Group.Neighborhood

/-!
# Finite characters and additive charts

Pull the image of a finite family of characters back through the
universal covering of a torus. Near zero the preimage is a vector
subspace. Its restriction gives a local additive uniformization.
For a compact group with no small subgroups, a separating family of
characters can be reduced to a finite separating family by compactness.
-/

@[expose] public section
noncomputable section

namespace NilBohr.HKM

open Set Filter Function Topology NilBohr.HKM.ClosedSubgroup
open scoped Topology

variable {A B ι : Type} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [AddCommGroup B] [TopologicalSpace B] [Fintype ι]

omit [IsTopologicalAddGroup A] in
private theorem open_hom {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    (f : V →+ A) {U : Set V} (hu : IsOpen U) (h0 : 0 ∈ U) (hi : U.InjOn f)
    (hc : Continuous f) (ho : IsOpenMap f) : IsLocalHomeomorph f := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  let W := (fun y => y-x) ⁻¹' U
  have hw : IsOpen W := hu.preimage (continuous_id.sub continuous_const)
  refine ⟨W,hw.mem_nhds (show x ∈ W by simpa [W]),?_⟩
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap (hc.comp continuous_subtype_val) _
    (ho.comp hw.isOpenEmbedding_subtypeVal.isOpenMap)
  intro y z he
  change f y.val = f z.val at he
  exact Subtype.ext (sub_left_inj.mp (hi y.property z.property
    (show f (y.val-x) = f (z.val-x) by rw [map_sub,map_sub,he])))

private theorem chart_of_image (L : LocalChart B ι)
    (χ : A →+ B) (hc : Continuous χ) (he : IsEmbedding χ)
    (hp : IsClosed (χ.range : Set B)) :
    ∃ (κ : Type) (_ : Fintype κ), Nonempty (LocalChart A κ) := by
  let P := χ.range.comap L.q
  let V := linearPart P
  let q := L.q.comp V.subtype.toAddMonoidHom
  have hq (v : V) : q v ∈ χ.range := linear_mem v.property
  let b := AddMonoidHom.ofInjective he.injective
  let f := b.symm.toAddMonoidHom.comp (q.codRestrict χ.range hq)
  have hval (v : V) : χ (f v) = L.q v.val :=
    AddMonoidHom.apply_ofInjective_symm he.injective _
  have hfc : Continuous f := by
    rw [he.continuous_iff]
    exact (L.continuous.comp continuous_subtype_val).congr (fun v => (hval v).symm)
  have hfo : IsOpenMap f := by
    apply IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.mpr
    intro S hS
    rw [mem_map] at hS
    obtain ⟨W,hw,hW⟩ := (mem_nhds_subtype _ _ _).mp hS
    have hc' : Tendsto χ (𝓝 0) (𝓝 0) := hc.tendsto' _ _ (map_zero χ)
    have h0 : L.e 0 = 0 := (congrFun L.agree 0).symm.trans (map_zero _)
    have ht : 0 ∈ L.e.target := h0 ▸ L.e.map_source L.source
    have hlog : Tendsto L.e.symm (𝓝 0) (𝓝 0) := by
      simpa only [h0] using L.e.tendsto_symm L.source
    have hlog' := hlog.comp hc'
    have hclosed : IsClosed (P : Set (ι → ℝ)) := hp.preimage L.continuous
    filter_upwards [hc' (L.e.open_target.mem_nhds ht),hlog' hw,
      hlog'.eventually (local_linear hclosed)] with a ha hl hv
    have hq' : L.q (L.e.symm (χ a)) = χ a := (congrFun L.agree _).trans (L.e.right_inv ha)
    let v : V := ⟨L.e.symm (χ a),hv ⟨a,hq'.symm⟩⟩
    have he' : f v = a := he.injective ((hval v).trans hq')
    exact he' ▸ (show f v ∈ S from hW (show v.val ∈ W from hl))
  let U := (Subtype.val : V → ι → ℝ) ⁻¹' L.e.source
  have hu : IsOpen U := L.e.open_source.preimage continuous_subtype_val
  have hi : U.InjOn f := by
    intro x hx y hy hxy
    apply Subtype.ext
    apply L.e.injOn hx hy
    rw [← congrFun L.agree _,← congrFun L.agree _,← hval,← hval,hxy]
  have hl := open_hom f hu L.source hi hfc hfo
  let κ := Fin (Module.finrank ℝ V)
  let e : (κ → ℝ) ≃L[ℝ] V := (Module.finBasis ℝ V).equivFunL.symm
  let a := f.comp e.toLinearEquiv.toLinearMap.toAddMonoidHom
  have ha : IsLocalHomeomorph a := hl.comp e.toHomeomorph.isLocalHomeomorph
  exact ⟨κ,inferInstance,⟨a,ha.continuous,(ha.localInverseAt 0).symm,
    ha.self_mem_localInverseAt_target,(ha.localInverseAt_symm _).symm⟩⟩

variable [CompactSpace A]

theorem localChart_of_characters (χ : A →+ (ι → UnitAddCircle))
    (hc : Continuous χ) (hi : Function.Injective χ) :
    ∃ (κ : Type) (_ : Fintype κ), Nonempty (LocalChart A κ) := by
  have he := hc.isClosedEmbedding hi
  exact chart_of_image (LocalChart.torus ι) χ hc he.isEmbedding he.isClosed_range

omit [IsTopologicalAddGroup A] in
/-- Finitely many characters suffice to put the common kernel into any
prescribed neighborhood of zero. -/
theorem small_characters (U : Set A) (hU : U ∈ 𝓝 (0 : A))
    (sep : ∀ x : A, x ≠ 0 → ∃ χ : A →+ UnitAddCircle, Continuous χ ∧ χ x ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (χ : A →+ (ι → UnitAddCircle)),
      Continuous χ ∧ ∀ a, χ a = 0 → a ∈ U := by
  classical
  let D := (interior U)ᶜ
  have hd : IsCompact D := isOpen_interior.isClosed_compl.isCompact
  have hn (x : D) : x.val ≠ 0 :=
    fun hx => x.property (hx.symm ▸ mem_interior_iff_mem_nhds.mpr hU)
  choose c hc hh using fun x : D => sep x.val (hn x)
  let V (x : D) := {a : A | c x a ≠ 0}
  have ho (x : D) : IsOpen (V x) := (isClosed_eq (hc x) continuous_const).isOpen_compl
  have hs : D ⊆ ⋃ x : D, V x := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hh _⟩
  obtain ⟨F,hF⟩ := hd.elim_finite_subcover V ho hs
  let χ : A →+ (F → UnitAddCircle) :=
    { toFun := fun a i => c i.val a
      map_zero' := funext fun i => map_zero (c i.val)
      map_add' := fun x y => funext fun i => map_add (c i.val) x y }
  refine ⟨F,inferInstance,χ,continuous_pi (fun i => hc i.val),?_⟩
  intro a ha
  by_contra hn
  obtain ⟨x,hx,he⟩ := mem_iUnion₂.mp (hF (show a ∈ D from fun h => hn (interior_subset h)))
  exact he (congrFun ha ⟨x,hx⟩)

theorem localChart_of_nss
    (hn : ∃ U ∈ 𝓝 (0 : A), ∀ a : A, (∀ n : ℕ, n • a ∈ U) → a = 0)
    (sep : ∀ x : A, x ≠ 0 → ∃ χ : A →+ UnitAddCircle, Continuous χ ∧ χ x ≠ 0) :
    ∃ (κ : Type) (_ : Fintype κ), Nonempty (LocalChart A κ) := by
  obtain ⟨U,hu,hs⟩ := hn
  obtain ⟨κ,_,χ,hc,hχ⟩ := small_characters U hu sep
  apply localChart_of_characters χ hc
  intro a b hab
  apply sub_eq_zero.mp
  apply hs
  intro n
  apply hχ
  rw [map_nsmul,map_sub,hab,sub_self,smul_zero]

theorem localChart_iff_nss
    (sep : ∀ x : A, x ≠ 0 → ∃ χ : A →+ UnitAddCircle, Continuous χ ∧ χ x ≠ 0) :
    (∃ (κ : Type) (_ : Fintype κ), Nonempty (LocalChart A κ)) ↔
      ∃ U ∈ 𝓝 (0 : A), ∀ a : A, (∀ n : ℕ, n • a ∈ U) → a = 0 := by
  constructor
  · rintro ⟨κ,_,⟨L⟩⟩
    exact L.nss
  · exact fun hn => localChart_of_nss hn sep

end NilBohr.HKM
