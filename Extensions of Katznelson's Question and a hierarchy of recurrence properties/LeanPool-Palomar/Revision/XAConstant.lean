module
public import Revision.XAStrip
public import Revision.XAFromOrbit

/-! An abelian polynomial with no residual periods is constant. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace


variable {A B : Type} [AddCommGroup A] [AddCommGroup B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] [T2Space B] {u v : Transform A B} {d : ℕ} {p : A → B}

variable [CompactSpace B]
theorem constant_reduced (hd : Divided A) (hp : Fits d p)
    (h : ∀ c ∈ periods (closure (Set.range p)), c = 0) (a : A) : p a = p 0 := by
  induction d with
  | zero => exact fits_zero.mp hp _
  | succ d ih =>
    apply ih
    rw [fits_iff]
    intro t e
    have ht := top_orbit hd hp t e
    have hc := top_const hp t e
    rw [hc] at ht
    rw [hc,h _ (const_period hp ht)]
    rfl


end Katznelson.Additive
end
