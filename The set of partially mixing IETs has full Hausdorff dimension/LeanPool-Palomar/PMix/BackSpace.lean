module

public import PMix.BackShift

/-! # A compact invertible system of past limits -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PMix.Back

variable {X : Type*} [TopologicalSpace X] {z w : ℤ → X}

variable [FirstCountableTopology X]

def slide (z : ℤ → X) : ↥(shadow z) ≃ₜ ↥(shadow z) where
  toFun w := ⟨move 1 w.val,stable w.property 1⟩
  invFun w := ⟨move (-1) w.val,stable w.property (-1)⟩
  left_inv w := Subtype.ext (by ext1 i; simp [move])
  right_inv w := Subtype.ext (by ext1 i; simp [move])
  continuous_toFun := ((continuous_move _).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_move _).comp continuous_subtype_val).subtype_mk _

variable [T2Space X] {K : Set X}

omit [FirstCountableTopology X] in
theorem shadow_bounded (h : ∀ i, z i ∈ K) (hc : IsCompact K) :
    (shadow z).Nonempty ∧ IsCompact (shadow z) := by
  have hk := isCompact_univ_pi (fun _ : ℤ ↦ hc)
  have hp : ∀ᶠ m in atTop, past z m ∈ Set.pi univ (fun _ ↦ K) :=
    .of_forall fun m i _ ↦ h _
  obtain ⟨x,_,hx⟩ := hk.exists_mapClusterPt (u := past z) (f := atTop) (le_principal_iff.mpr hp)
  exact ⟨⟨x,hx⟩,hk.of_isClosed_subset (shadow_closed _) fun _ hw ↦
    hk.isClosed.mem_of_mapClusterPt hw hp⟩

end PMix.Back
