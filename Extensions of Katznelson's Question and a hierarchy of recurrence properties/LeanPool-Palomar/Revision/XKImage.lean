module
public import Revision.XKLength

/-! Transport the filtration to any Hausdorff quotient that kills a full commutator level. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression

variable {G H : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [T2Space H]

def imageTower (f : G →* H) (hf : Continuous f) (ho : Surjective f)
    (r : ℕ) (hr : levels G r ≤ f.ker) : Tower H where
  N i := (levels G i).map f
  begin' := by
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := ho y
    exact ⟨x,trivial,rfl⟩
  step k := Subgroup.map_mono (reduceLevel k)
  closed k := ((levels_closed k).isCompact.image hf).isClosed
  descend k := by
    rintro _ ⟨x,hx,rfl⟩ b
    obtain ⟨z,rfl⟩ := ho b
    exact ⟨_,deeper (n:=k) hx z,by simp [bracket]⟩
  d := r
  end' := by
    apply le_bot_iff.mp
    rintro _ ⟨x,hx,rfl⟩
    exact Subgroup.mem_bot.mpr (hr hx)


end Katznelson.RightGroup
end
