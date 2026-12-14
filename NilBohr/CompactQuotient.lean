module

public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Separation.Regular

/-! A closed equivalence relation on a compact metrizable space has a metrizable quotient. -/

@[expose] public section
namespace NilBohr

open TopologicalSpace Set Topology

/-- The quotient projection is closed. Its compact fibres can be separated
by disjoint open sets and covered by finite unions of basic open sets.
Passing to the largest saturated open subsets gives a Hausdorff countable
base downstairs, so the Urysohn metrization theorem applies. -/
theorem continuous_quotient {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] (r : Setoid X) (hr : IsClosed {z : X × X | r.r z.1 z.2}) :
    MetrizableSpace (Quotient r) := by
  classical
  let p : X → Quotient r := Quotient.mk r
  have hp : IsQuotientMap p := isQuotientMap_quotient_mk'
  have fiber (y : Quotient r) : IsClosed (p ⁻¹' {y}) := by
    obtain ⟨z,rfl⟩ := hp.surjective y
    have he : (p ⁻¹' {p z}) = ((fun t : X => (t,z)) ⁻¹' {w : X × X | r.r w.1 w.2}) :=
      Set.ext fun x => Quotient.eq
    rw [he]
    exact hr.preimage (continuous_id.prodMk continuous_const)
  have hc : IsClosedMap p := by
    intro A hA
    apply hp.isClosed_preimage.mp
    let E := {z : X × X | r.r z.1 z.2} ∩ Prod.snd ⁻¹' A
    have he : p ⁻¹' (p '' A) = Prod.fst '' E := by
      ext x
      constructor
      · rintro ⟨z,hz,hzx⟩
        exact ⟨(x,z),⟨Quotient.exact hzx.symm,hz⟩,rfl⟩
      · rintro ⟨⟨u,v⟩,⟨huv,hv⟩,rfl⟩
        exact ⟨v,hv,(Quotient.sound huv).symm⟩
    rw [he]
    exact ((hr.inter (hA.preimage continuous_snd)).isCompact.image continuous_fst).isClosed
  let W (U : Set X) := (p '' Uᶜ)ᶜ
  have hw (U : Set X) (hU : IsOpen U) : IsOpen (W U) := (hc _ hU.isClosed_compl).isOpen_compl
  have hwiff (y : Quotient r) (U : Set X) : y ∈ W U ↔ p ⁻¹' {y} ⊆ U := by
    constructor
    · intro hy x hx
      by_contra hn
      exact hy ⟨x,hn,hx⟩
    · rintro h ⟨x,hx,e⟩
      exact hx (h (show x ∈ p ⁻¹' {y} from e))
  let : T2Space (Quotient r) := ⟨by
    intro y z hyz
    have hd : Disjoint (p ⁻¹' {y}) (p ⁻¹' {z}) := Set.disjoint_left.mpr fun x hy hz =>
      hyz ((show p x = y from hy).symm.trans (show p x = z from hz))
    obtain ⟨U,V,hU,hV,hy,hz,hdis⟩ := normal_separation (fiber y) (fiber z) hd
    refine ⟨W U,W V,hw _ hU, hw _ hV,(hwiff _ _).mpr hy,(hwiff _ _).mpr hz,?_⟩
    apply Set.disjoint_left.mpr
    intro w hwu hwv
    obtain ⟨x,rfl⟩ := hp.surjective w
    exact Set.disjoint_left.mp hdis ((hwiff _ _).mp hwu (show x ∈ p ⁻¹' {p x} from rfl))
      ((hwiff _ _).mp hwv (show x ∈ p ⁻¹' {p x} from rfl))⟩
  let B := countableBasis X
  let cover : Finset B → Set X := fun A => ⋃ i ∈ A, i.val
  let F : Finset B → Set (Quotient r) := fun A => W (cover A)
  have hb : IsTopologicalBasis (Set.range F) := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨A,rfl⟩
      exact hw _ (isOpen_biUnion fun i _ => isOpen_of_mem_countableBasis i.prop)
    · intro y U hy ho
      let K := p ⁻¹' {y}
      have hex (x : K) : ∃ i : B, x.val ∈ i.val ∧ i.val ⊆ p ⁻¹' U := by
        have hm : x.val ∈ p ⁻¹' U := by
          rw [mem_preimage,show p x.val = y from x.property]
          exact hy
        obtain ⟨b,hb,hx,hbu⟩ :=
          (isBasis_countableBasis X).exists_subset_of_mem_open hm (ho.preimage hp.continuous)
        exact ⟨⟨b,hb⟩,hx,hbu⟩
      choose i hi hsub using hex
      have hcov : K ⊆ ⋃ x : K, (i x).val := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hi _⟩
      obtain ⟨A,hA⟩ := (fiber y).isCompact.elim_finite_subcover (fun x : K => (i x).val)
        (fun x => isOpen_of_mem_countableBasis (i x).prop) hcov
      refine ⟨F (A.image i), mem_range_self _, (hwiff _ _).mpr ?_, ?_⟩
      · intro z hz
        obtain ⟨x,hx,hm⟩ := mem_iUnion₂.mp (hA hz)
        exact mem_iUnion₂.mpr ⟨i x,Finset.mem_image_of_mem _ hx,hm⟩
      · intro z hz
        obtain ⟨x,rfl⟩ := hp.surjective z
        have hm := (hwiff _ (cover (A.image i))).mp hz (show x ∈ p ⁻¹' {p x} from rfl)
        obtain ⟨b,hb,hx⟩ := mem_iUnion₂.mp hm
        obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hb
        exact hsub u hx
  let : SecondCountableTopology (Quotient r) := hb.secondCountableTopology (Set.countable_range F)
  infer_instance

end NilBohr
