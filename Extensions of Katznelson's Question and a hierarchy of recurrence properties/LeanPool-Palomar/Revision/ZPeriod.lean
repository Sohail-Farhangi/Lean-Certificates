module
public import Revision.ZRound
public import Revision.ZRepeat

/-! Infinitely many overlaps give a nonzero centered relative space invariant under a positive power. -/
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
namespace Tile
variable (P : Tile Y H)
theorem periodic (he : Transitive φ H) (hs : Stable Y H) (h : Respect Y g)
    (ht : Transports g H H) (hc : P.Central) (hd : P.Dark)
    (ho : ∃ᶠ n in atTop, P.overlap h ht n ≠ ⊥) :
    ∃ (U : Tile Y H) (k : ℤ), U.Dark ∧ U.space ≠ ⊥ ∧ 0 < k ∧
      ∀ x, (g^k) x ∈ U.space ↔ x ∈ U.space := by
  have hf : (Set.range (P.overlap h ht)).Finite :=
    P.intersections he hs (fun n : ℤ => P.shift (h.zpow n) (ht.zpow n))
      (fun n => P.shift_central _ _ hc)
  obtain ⟨n,m,hn,hn',hp,hm⟩ := repeat_pair _ hf (· ≠ ⊥) ho
  let Q := P.shift (h.zpow (-n)) (ht.zpow (-n))
  obtain ⟨U,hU⟩ := P.piece Q (P.commute hc Q.local_op Q.symm)
  change U.space = P.overlap h ht (-n) at hU
  refine ⟨U,m-n,?_,?_,by omega,fun x => by rw [hU]; exact P.diff h ht hp hm x⟩
  · intro x hx; rw [hU] at hx; exact hd x hx.1
  rw [hU]
  intro ht'
  apply hn'
  apply eq_bot_iff.mpr
  intro y hy
  obtain ⟨x,rfl⟩ := (g^n).surjective y
  rw [P.round h ht n,ht',Submodule.mem_bot] at hy
  rw [hy,map_zero,Submodule.mem_bot]
end Tile

end Katznelson.Lifting.Averaging.ZeroMean
end
