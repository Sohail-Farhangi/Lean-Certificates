module
public import Revision.ZTurn
public import Revision.ZApart

/-! If a centered tile has finite orbit under the enlarged group, it must vanish when that group has no centered tiles. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R} {Y : Base φ} {H : Acts R}
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {H' : Acts R} {g : Sym R}
def PureBase (Y : Base φ) (H : Acts R) := ∀ U : Tile Y H, U.Dark → U.space = ⊥

namespace Tile
variable (P : Tile Y H)
theorem finite_pass [Nonempty ι] (he : Transitive φ H) (hs : Stable Y H)
    (hd : P.Dark) (hi : ∀ a ∈ H', a⁻¹ ∈ H') (hh : ∀ a ∈ H', Respect Y a)
    (hp : PureBase Y H') (G : ι → Sym R)
    (hr : ∀ i, Respect Y (G i)) (ht : ∀ i, Transports (G i) H H)
    (h : ∀ a ∈ H', ∀ i, ∃ j, ∀ x ∈ P.space, ∃ y ∈ P.space, a (G i x) = G j y) :
    P.space = ⊥ := by
  obtain ⟨U,hu⟩ := P.orbit he hs G hr ht
  have hx (a : Sym R) (ha : a ∈ H') (x : R) : a x ∈ U.space ↔ x ∈ U.space := by
    refine ⟨fun hax => ?_,P.turn hu hr (hh a ha) (h a ha) x⟩
    have ht' : a.symm (a x) ∈ U.space :=
      P.turn hu hr (hh _ (hi a ha)) (h _ (hi a ha)) _ hax
    simpa using ht'
  have hz : U.space = ⊥ := hp (U.enlarge H' hh hx) (P.orbit_dark hd hu hr)
  apply eq_bot_iff.mpr
  intro x hmem
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hm := P.orbit_le hu i (hr i) x hmem
  rw [hz,Submodule.mem_bot,map_eq_zero_iff _ (G i).injective] at hm
  rwa [Submodule.mem_bot]
end Tile

end Katznelson.Lifting.Averaging.ZeroMean
end
