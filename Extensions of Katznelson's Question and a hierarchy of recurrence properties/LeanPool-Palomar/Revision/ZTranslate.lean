module
public import Revision.ZSend

/-! Transport of a finite-rank relative module by an extension isomorphism. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Matrix
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R} {Y : Base φ} {H : Acts R}
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {H' : Acts R} {g : Sym R}
namespace Tile
variable (P : Tile Y H) (h : Respect Y g) (ht : Transports g H H')
def shift (h : Respect Y g) (ht : Transports g H H') : Tile Y H' where
  I := P.I
  finite := inferInstance
  u := g ∘ P.u
  frame := fun i => (h.rotate P.u P.u (P.u i)).symm.trans (congrArg g (P.frame i))
  comm := h.send_local ht P.comm (h.rotate _ _)

include h ht
theorem shift_mem (x : R) : g x ∈ (P.shift h ht).space ↔ x ∈ P.space := by
  rw [← fixed,← fixed]
  change Y.K (g ∘ P.u) (g ∘ P.u) (g x) = g x ↔ Y.K P.u P.u x = x
  rw [← h.rotate,g.injective.eq_iff]

theorem shift_dark (hd : P.Dark) : (P.shift h ht).Dark := by
  intro x hx
  obtain ⟨a,rfl⟩ := g.surjective x
  rw [← h.eqv,hd _ ((P.shift_mem h ht a).mp hx),map_zero]

theorem shift_central (hc : P.Central) : (P.shift h ht).Central := by
  intro L hl hs x hx
  obtain ⟨a,rfl⟩ := g.surjective x
  let M := g.symm.toLinearMap.comp (L.comp g.toLinearMap)
  have hm (b : R) : g⁻¹ (L b) = M (g⁻¹ b) := by
    change g.symm (L b) = g.symm (L (g (g.symm b)))
    rw [g.apply_symm_apply]
  have he := hc M (h.inv.send_local ht.inv hl hm) (h.inv.send_symm hs hm)
    a ((P.shift_mem h ht a).mp hx)
  have he' := (P.shift_mem h ht _).mpr he
  change g (g.symm (L (g a))) ∈ _ at he'
  rwa [g.apply_symm_apply] at he'
end Tile

end Katznelson.Lifting.Averaging.ZeroMean
end
