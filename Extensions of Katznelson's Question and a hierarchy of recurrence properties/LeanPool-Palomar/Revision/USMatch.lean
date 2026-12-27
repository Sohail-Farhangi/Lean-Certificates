module
public import Revision.USNear
public import Mathlib.Order.WellQuasiOrder

/-! Compactness at a limit stage in lexicographic matching. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Stability

variable {I J K : Type} [TopologicalSpace K] [Group K] [CompactSpace K] [T2Space K]
  {H V : Subgroup (I → K)} [LinearOrder J]

def prior (f : J → I) (b : J) := f '' Set.Iio b

theorem gather {f : J → I} {x : I → K} {S : Set J}
    (hc : IsClosed (H : Set (I → K)))
    (h : ∀ a ∈ S, Projected (insert (f a) (prior f a)) x H) :
    Projected (f '' S) x H := by
  classical
  let E := fun a : S => {y : I → K | x (f a.val) = y (f a.val)}
  have he (a : S) : IsClosed (E a) := isClosed_eq continuous_const (continuous_apply _)
  have hn (L : Finset S) : ((H : Set (I → K)) ∩ ⋂ a ∈ L, E a).Nonempty := by
    rcases L.eq_empty_or_nonempty with rfl|hl
    · exact ⟨1,H.one_mem,by simp⟩
    obtain ⟨a,_,ha⟩ := Finset.exists_max_image L Subtype.val hl
    obtain ⟨y,hy,he'⟩ := h _ a.property
    refine ⟨y,hy,Set.mem_iInter₂.mpr fun b hb => he' (f b.val) ?_⟩
    rcases lt_or_eq_of_le (ha _ hb) with hlt|heq
    · exact Or.inr ⟨_,hlt,rfl⟩
    exact Or.inl (congrArg f heq)
  obtain ⟨y,hy,hy'⟩ := hc.isCompact.inter_iInter_nonempty E he hn
  refine ⟨y,hy,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  exact Set.mem_iInter.mp hy' ⟨a,ha⟩

theorem matched [WellFoundedLT J] (f : J → I) (hf : Surjective f)
    (hc : IsClosed (H : Set (I → K))) (hh : Diagonal H) (hv : Diagonal V)
    (h : ∀ a, residual (prior f a) (f a) H V ≤ lastGroup (prior f a) (f a) H) :
    V ≤ H := by
  intro x hx
  have he (a : J) : Projected (insert (f a) (prior f a)) x H := by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      exact lift_last hv hh (h a) hx (gather hc (fun b hb => ih b hb))
  obtain ⟨y,hy,hm⟩ := gather (S:=Set.univ) hc (fun a _ => he a)
  have heq : x = y := funext fun i => hm i (by
    obtain ⟨a,rfl⟩ := hf i; exact ⟨a,trivial,rfl⟩)
  exact heq.symm ▸ hy


end Stability

end RegisterAction

end Katznelson.Lifting
end
