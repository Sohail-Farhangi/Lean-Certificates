module
public import Revision.ZRespect
public import Revision.ZTransport

/-! Localization and symmetry behave naturally under change of variables. -/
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

namespace Respect
variable {L M : Module.End ℝ R}

theorem send_local (h : Respect Y g) (ht : Transports g H H')
    (hl : Local Y H L) (hm : ∀ x, g (L x) = M (g x)) : Local Y H' M := by
  constructor
  · intro a ha x
    obtain ⟨b,rfl⟩ := g.surjective a
    obtain ⟨y,rfl⟩ := g.surjective x
    have hb : b ∈ Y.S := by simpa using (show g.symm (g b) ∈ Y.S from h.inv.mem ha)
    rw [← map_mul,← hm,hl.1 _ hb,map_mul,hm]
  intro a ha x
  obtain ⟨b,hb,e⟩ := ht.along a ha
  obtain ⟨y,rfl⟩ := g.surjective x
  rw [← hm,e,e,← hm,hl.2 _ hb]

theorem send_symm (h : Respect Y g) (hl : Symmetric φ L) (hm : ∀ x, g (L x) = M (g x)) :
    Symmetric φ M := by
  intro x y
  obtain ⟨a,rfl⟩ := g.surjective x
  obtain ⟨b,rfl⟩ := g.surjective y
  rw [← hm,← hm,← map_mul,← map_mul,h.state,h.state,hl]
end Respect

end Katznelson.Lifting.Averaging.ZeroMean
end
