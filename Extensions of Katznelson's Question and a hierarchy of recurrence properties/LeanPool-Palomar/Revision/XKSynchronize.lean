module
public import Revision.XKFinite
public import Revision.XKSeen
public import Revision.XKBroadcast

/-! Uniform finite-sums returns of centered polynomials to neighborhoods of the context class. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression
open Hull Drive
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X} [Fact (Distal T)]

open Polynomial
theorem synchronized (hm : T.Minimal) (x : X) {U : Set X} (hu : IsOpen U)
    (hx : ∀ y, Agree T Set.univ x y → y ∈ U)
    (P : Finset (Polynomial ℤ)) (hp : ∀ p ∈ P, p.eval 0 = 0)
    (a : Stream' ℤ) :
    ∃ D : Finset ℤ, (∀ k ∈ D, Hindman.FS a k) ∧
      ∀ n : ℤ, ∃ k ∈ D, ∀ p ∈ P, T (p.eval (k*n)) x ∈ U := by
  obtain ⟨d,hd⟩ := approx hm x hu hx
  let A := layer hm d
  have := A.haus hm
  have := separated A hm
  let W := (A.send '' Uᶜ)ᶜ
  have ho : IsOpen W := (hu.isClosed_compl.isCompact.image A.cont).isClosed.isOpen_compl
  have he : A.send x ∈ W := by
    rintro ⟨y,hy,hs⟩
    exact hy (hd _ ((A.same _ _).mp hs.symm))
  let f := QuotientGroup.mk' (invisible A)
  obtain ⟨D,hD,h⟩ := broadcast (observed hm d) (f (step T 1)) P hp
    (ho.preimage (watches A x)) (show watching A x 1 ∈ W from he) a
  refine ⟨D,hD,fun n => ?_⟩
  obtain ⟨k,hk,hj⟩ := h n
  refine ⟨k,hk,fun p e => ?_⟩
  have hh := hj p e
  rw [←map_zpow,power_step] at hh
  exact Classical.byContradiction fun hu' => hh ⟨_,hu',rfl⟩


end Katznelson.RightGroup
end
