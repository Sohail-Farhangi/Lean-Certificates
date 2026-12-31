module

public import PCoeff.TriadTrap

/-! # Infinite components of localized triples have the required region property -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Triad
open PMix.Sectors
open scoped Classical
variable {X Γ : Type*} {g : Γ → X → X} {U V W : Set X} {a b c x y z : X}
  {e f : Equiv.Perm X} {n : ℕ}


theorem region (hm : Moves g) (hi : (cluster (patches g 3) x).Infinite) :
    HasRegion g x := by
  by_cases hn : Tight g x
  · obtain ⟨U,hu,⟨a,ha,ha'⟩,_⟩ := exit hi (finite_singleton x) (mem_singleton x)
    have hx : x ∈ U := (mem_singleton_iff.mp ha) ▸ ha'
    obtain ⟨V,hv,⟨z,hz,hz'⟩,w,hw,hw'⟩ := exit hi hu.2.1 hx
    have huv : U ≠ V := fun h ↦ hw' (h.symm ▸ hw)
    have ht := step hu hx hz
    apply False.elim
    apply hi
    apply (hu.2.1.union hv.2.1).subset
    have hc : ClosedUnder (patches g 3) (U ∪ V) := by
      rintro W hh ⟨y,(hy|hy),hy'⟩
      · exact no_exit hm hn hu hv ht hz hz' huv hh hy' hy
      rw [union_comm]
      exact no_exit hm hn hv hu ht hz' hz huv.symm hh hy' hy
    exact fun _ hy ↦ hy _ hc (.inl hx)
  unfold Tight at hn
  push Not at hn
  obtain ⟨z,hz,hc⟩ := hn
  exact hc.region hz hi

end Triad

end PMix.Fixed
