module
public import Katznelson.Statements

/-! Clopen coding is a continuous factor on the original minimal system. -/
@[expose] public section
noncomputable section
namespace Katznelson.Reading
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {T : System X} {U : Set X} {R : Set ℕ}

omit [CompactSpace X] [Nonempty X] in
theorem continuous_name (h : IsClopen U) : Continuous (name T U) := by
  classical
  apply continuous_pi
  intro i
  rw [continuous_def]
  intro V _
  have ho : IsClopen (T i ⁻¹' U) := h.preimage (T.cont i)
  by_cases ht : true ∈ V <;> by_cases hf : false ∈ V
  · have hh : V = univ := eq_univ_of_forall (by rintro (_|_); assumption; assumption)
    rw [hh,preimage_univ]
    exact isOpen_univ
  · have hh : V = {true} := by ext b; cases b <;> simp [hf,ht]
    rw [hh]
    simpa only [Set.preimage,mem_singleton_iff,name_eq] using ho.isOpen
  · have hh : V = {false} := by ext b; cases b <;> simp [hf,ht]
    rw [hh]
    convert ho.isClosed.isOpen_compl using 1
    ext x
    simp [name]
  have hh : V = ∅ := by ext b; cases b <;> simp [hf,ht]
  simp [hh]

theorem binary_factor (hm : T.Minimal) (hu : IsClopen U)
    (hn : U.Nonempty) (e : ¬ T.Returns R U) :
    ∃ Y : Binary, Y.Avoids R ∧ Nonempty (Factor T Y.act) := by
  have hc : Continuous (name T U) := continuous_name hu
  have hi : σ.Invariant (range (name T U)) := by
    rintro j _ ⟨x,rfl⟩
    exact ⟨_,name_shift _ _ _ _⟩
  let S := σ.Restricted (range (name T U)) hi
  let π : Factor T S := {
    f := fun x => ⟨name T U x,mem_range_self x⟩
    cont := hc.subtype_mk _
    onto := by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩
    intertwine := fun j x => Subtype.ext (name_shift T U j x) }
  let Y : Binary := ⟨_,range_nonempty _,(isCompact_range hc).isClosed,hi,π.minimal hm⟩
  refine ⟨Y,⟨?_,?_⟩,⟨π⟩⟩
  · obtain ⟨x,hx⟩ := hn
    exact ⟨π.f x,(name_eq T U x 0).mpr (by rwa [T.zero])⟩
  rintro ⟨n,hR,hp,⟨_,x,rfl⟩,h₁,h₂⟩
  change name T U x 0 = true at h₁
  change name T U x (0+n) = true at h₂
  rw [name_eq,T.zero] at h₁
  rw [zero_add,name_eq] at h₂
  exact e ⟨_,hR,hp,x,h₁,h₂⟩

end Katznelson.Reading
end
