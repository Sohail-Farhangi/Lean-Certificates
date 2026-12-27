module
public import Revision.XQInside
public import Revision.XQMove

/-! A finite list of translates covering the class, each translate preserving access to all prescribed targets. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X} [Fact (Distal T)]
variable {F P : Finset Pol} {b : Pol} {d : ℕ}

variable {V : Pol → Set X} {W Z : Set X} {x : X} {L : Finset ℤ}

structure Canopy (T : System X) (F : Finset Pol) (V : Pol → Set X) (W : Set X)
    (L : Finset ℤ) (Z : Set X) : Prop where
  reg : Region T Z
  cover : ∀ y ∈ Z, ∃ i ∈ L, T i y ∈ V 0
  inW : ∀ i ∈ L, ∀ y ∈ Z, T i y ∈ W
  reach : ∀ i ∈ L, ∀ y ∈ Z, ∀ p ∈ F, T i y ∈ nearSet T (V p)

theorem canopy (hm : T.Minimal) (hr : Ready T F d V W x) :
    ∃ L Z, Canopy T F V W L Z ∧ x ∈ Z := by
  let K := {y | Agree T Set.univ x y}
  let H := W ∩ {y | ∀ p ∈ F, y ∈ nearSet T (V p)}
  have hh : Region T H := (Region.mk hr.zone hr.ambient).inter
    (Region.all F (fun p => nearSet T (V p)) (fun i hi =>
      ⟨near_open hm (hr.opens i hi),whole_near _⟩))
  let U := V 0 ∩ H
  have hu : IsOpen U := hr.base.inter hh.op
  have hx : x ∈ U := ⟨hr.init,hr.seed,hr.common⟩
  let J := {i : ℤ // T i x ∈ H}
  let A := station hm Set.univ
  have hc : IsClosed K :=
    A.closed.preimage (show Continuous (fun y : X => (x,y)) from
      continuous_const.prodMk continuous_id)
  let B (i : J) := T i.val ⁻¹' V 0
  obtain ⟨D,hD⟩ := hc.isCompact.elim_finite_subcover B (fun i => hr.base.preimage (T.cont _))
    (by
      intro y hy
      obtain ⟨i,hi⟩ := hm y U hu ⟨x,hx⟩
      have e := hh.full _ hi.2 _ (agree_time (A.eqv.symm hy) i)
      exact Set.mem_iUnion.mpr ⟨⟨i,e⟩,hi.1⟩)
  let L : Finset ℤ := D.image Subtype.val
  let M := ⋃ i ∈ L, T i ⁻¹' V 0
  have hM : IsOpen M := isOpen_biUnion fun i _ => hr.base.preimage (T.cont i)
  have he : K ⊆ M := by
    intro y hy
    obtain ⟨i,hi,e⟩ := Set.mem_iUnion₂.mp (hD hy)
    exact Set.mem_iUnion₂.mpr ⟨i.val,Finset.mem_image_of_mem _ hi,e⟩
  obtain ⟨Z,hz,hz',hzM⟩ := inside hm hM (x:=x) fun _ h => he h
  let E := {y : X | ∀ i ∈ L, T i y ∈ H}
  have hE : Region T E := Region.all L (fun i => T i ⁻¹' H) (fun i _ => hh.pull i)
  refine ⟨L,Z ∩ E,⟨hz.inter hE,fun _ hy => by
    obtain ⟨i,hi,ht⟩ := Set.mem_iUnion₂.mp (hzM hy.1)
    exact ⟨i,hi,ht⟩,
    fun i hi _ hy => (hy.2 i hi).1,fun i hi _ hy => (hy.2 i hi).2⟩,hz',?_⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  exact j.property


end Katznelson.Progression
end
