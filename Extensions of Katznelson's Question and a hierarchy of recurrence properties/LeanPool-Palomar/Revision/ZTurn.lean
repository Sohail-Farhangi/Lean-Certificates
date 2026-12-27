module
public import Revision.ZJoin

/-! Movement of the finite span is tested on its translates. -/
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
theorem turn {U : Tile Y H} {G : ι → Sym R}
    (hu : U.space = Y.block (fun l : P.I × ι => G l.2 (P.u l.1)))
    (hr : ∀ i, Respect Y (G i)) {a : Sym R} (ha : Respect Y a)
    (h : ∀ i, ∃ j, ∀ x ∈ P.space, ∃ y ∈ P.space, a (G i x) = G j y)
    (x : R) (hx : x ∈ U.space) : a x ∈ U.space := by
  rw [hu] at hx
  obtain ⟨c,hc,rfl⟩ := hx
  simp only [dotProduct,map_sum,map_mul]
  apply U.space.sum_mem
  rintro ⟨k,i⟩ _
  obtain ⟨j,hj⟩ := h i
  obtain ⟨y,hy,he⟩ := hj (P.u k) (P.entry k)
  apply U.overSpace _ (ha.mem (hc _))
  rw [he]
  exact P.orbit_le hu j (hr j) y hy

theorem orbit_dark {U : Tile Y H} {G : ι → Sym R} (hd : P.Dark)
    (hu : U.space = Y.block (fun l : P.I × ι => G l.2 (P.u l.1)))
    (hr : ∀ i, Respect Y (G i)) : U.Dark := by
  intro x hx
  rw [hu] at hx
  obtain ⟨c,hc,rfl⟩ := hx
  simp only [dotProduct,map_sum,Y.pull _ (hc _),← (hr _).eqv,hd _ (P.entry _),map_zero,
    mul_zero,sum_const_zero]
end Tile

end Katznelson.Lifting.Averaging.ZeroMean
end
