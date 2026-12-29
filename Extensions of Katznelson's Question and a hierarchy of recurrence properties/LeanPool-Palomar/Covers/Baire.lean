module
public import Revision.TMotion

/-! Dense positive powers in a Polish closure of compatible torus actions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [SecondCountableTopology G] [IsCompletelyMetrizableSpace G]

def Balls (D : Set G) (V : Set G) := {g : closure D | ∃ n : ℕ, g.val ^ n ∈ V}

omit [T2Space G] [SecondCountableTopology G] [IsCompletelyMetrizableSpace G] in
theorem balls_open (D : Set G) {V : Set G} (ho : IsOpen V) : IsOpen (Balls D V) := by
  have e : Balls D V = ⋃ n : ℕ, (fun g : closure D => g.val ^ n) ⁻¹' V := by
    ext x; simp [Balls]
  rw [e]
  exact isOpen_iUnion fun n => ho.preimage (continuous_subtype_val.pow n)

def CanTurn (D : Set G) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, ∀ U ∈ 𝓝 a, ∃ y ∈ U ∩ D, ∃ n : ℕ, y^n = b

omit [T2Space G] [SecondCountableTopology G] [IsCompletelyMetrizableSpace G]
    [IsTopologicalGroup G] in
theorem balls_dense {D V : Set G} (h : CanTurn D) (he : (V ∩ D).Nonempty) :
    Dense (Balls D V) := by
  obtain ⟨b,hb,hb'⟩ := he
  intro g
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  apply closure_minimal _ isClosed_closure g.property
  intro a ha
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨y,⟨hy,hd⟩,n,rfl⟩ := h a ha b hb' U hU
  exact ⟨y,hy,⟨⟨y,subset_closure hd⟩,⟨n,hb⟩,rfl⟩⟩

omit [T2Space G] in
theorem generate {D U : Set G} (h : CanTurn D) (h1 : (1:G) ∈ D)
    (hU : U ∈ 𝓝 (1:G)) :
    ∃ g ∈ U ∩ closure D, D ⊆ closure (Set.range fun n : ℕ => g^n) := by
  let S := ↥(countableBasis G)
  let _ : Countable S := countable_countableBasis G
  let _ : IsCompletelyMetrizableSpace (closure D) := isClosed_closure.isCompletelyMetrizableSpace
  have he : ∀ᶠ g in residual (↥(closure D)), ∀ V : S,
      (V.val ∩ D).Nonempty → g ∈ Balls D V.val := by
    refine eventually_countable_forall.mpr fun V => ?_
    by_cases hv : (V.val ∩ D).Nonempty
    · exact Filter.mem_of_superset (residual_of_dense_open (balls_open D (isOpen_of_mem_countableBasis V.property))
        (balls_dense h hv)) fun _ hx _ => hx
    exact Eventually.of_forall fun _ hc => (hv hc).elim
  have hd := dense_of_mem_residual he
  let y : closure D := ⟨1,subset_closure h1⟩
  obtain ⟨g,hg,hb⟩ := mem_closure_iff_nhds.mp (hd y) _
    ((continuous_subtype_val.tendsto y) hU)
  refine ⟨g.val,⟨hg,g.property⟩,fun a ha => mem_closure_iff.mpr ?_⟩
  intro V ho hv
  obtain ⟨W,hw,hw',hs⟩ := (isBasis_countableBasis G).exists_subset_of_mem_open hv ho
  obtain ⟨n,hn⟩ := hb ⟨W,hw⟩ ⟨a,hw',ha⟩
  exact ⟨_,hs hn,⟨n,rfl⟩⟩

end Katznelson.Eleven
end
