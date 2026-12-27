module
public import Revision.ZEnlarge
public import Revision.ZPack
public import Revision.ZRecover

/-! The relative span of any finite family of translates is again a finite space for the normalized action. -/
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
theorem orbit (he : Transitive φ H) (hs : Stable Y H) (G : ι → Sym R)
    (hr : ∀ i, Respect Y (G i)) (ht : ∀ i, Transports (G i) H H) :
    ∃ U : Tile Y H, U.space = Y.block (fun l : P.I × ι => G l.2 (P.u l.1)) := by
  classical
  have hA (i : ι) : ∃ A : Rule Y H P.I, G i ∘ P.u ∈ A.sol :=
    Y.recover (P.shift (hr i) (ht i)).frame hs (P.shift (hr i) (ht i)).comm
  choose A ha using hA
  exact of_rule he hs (Rule.pack_sol ha)

theorem orbit_le {U : Tile Y H} {G : ι → Sym R}
    (hu : U.space = Y.block (fun l : P.I × ι => G l.2 (P.u l.1)))
    (i : ι) (hi : Respect Y (G i)) (x : R) (hx : x ∈ P.space) : G i x ∈ U.space := by
  obtain ⟨a,ha,rfl⟩ := hx
  simp only [dotProduct,map_sum,map_mul]
  apply U.space.sum_mem
  intro j _
  apply U.overSpace _ (hi.mem (ha _))
  rw [hu]
  exact Y.in_block _ (j,i)
end Tile

end Katznelson.Lifting.Averaging.ZeroMean
end
