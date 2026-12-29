module
public import Covers.Mass

/-! The point-mass embedding and its separating coordinates. -/
@[expose] public section
noncomputable section
namespace Katznelson.Belief
open Set Filter Topology Function TopologicalSpace Routing

namespace Law
variable {S : Set Profile}

def bit (i : ℕ) (b : Bool) : Event :=
  ⟨(fun p : Profile => p i) ⁻¹' {b}, (isClopen_discrete _).preimage (continuous_apply _)⟩

@[simp] theorem in_bit (i : ℕ) (b : Bool) (p : Profile) : p ∈ bit i b ↔ p i = b := Iff.rfl

theorem bit_flip (i : ℕ) (b : Bool) : (bit i b)ᶜ = bit i (!b) := by
  apply Clopens.ext
  ext p
  change (¬p i = b) ↔ p i = (!b)
  cases b <;> cases p i <;> decide

theorem point_cont : Continuous (point (S:=S)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro C
  apply continuous_iff_continuousAt.mpr
  intro p
  have hc : IsClopen ((Subtype.val : S → Profile) ⁻¹' (C:Set Profile)) :=
    C.isClopen.preimage continuous_subtype_val
  by_cases hp : p.val ∈ C
  · apply (continuousAt_const (y:=(1:ℝ))).congr
    filter_upwards [hc.2.mem_nhds (show p ∈ _ from hp)] with q hq using (hit_yes hq).symm
  apply (continuousAt_const (y:=(0:ℝ))).congr
  filter_upwards [hc.1.isOpen_compl.mem_nhds (show p ∈ _ from hp)] with q hq using (hit_no hq).symm

theorem point_injective : Injective (point (S:=S)) := by
  intro p q he
  apply Subtype.ext
  funext i
  by_contra hn
  have hh : hit p.val (bit i (p.val i)) = hit q.val (bit i (p.val i)) :=
    congrFun (congrArg Subtype.val he) _
  rw [hit_yes (show p.val ∈ bit i (p.val i) from rfl),
    hit_no (show q.val ∉ bit i (p.val i) from Ne.symm hn)] at hh
  exact one_ne_zero hh

end Law

end Katznelson.Belief
end
