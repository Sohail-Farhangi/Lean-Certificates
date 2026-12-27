module
public import Revision.USMove

/-! Application to the actual configuration subgroups in equation (16.5). -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Stability
variable {A : Register} {K : Type} [Group K] [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [IsTopologicalGroup K] (P : Pack A K)

def rotated (p : Ultra) : Pack A K where
  H :=
    { carrier := turn A p (P.H : Set (Array A K))
      one_mem' := by
        intro U hu
        exact Eventually.of_forall fun _ => ⟨_,⟨1,P.H.one_mem,rfl⟩,mem_of_mem_nhds hu⟩
      mul_mem' := by
        intro a b ha hb
        have he : (P.H : Set (Array A K)) * (P.H : Set (Array A K)) ⊆ P.H := by
          rintro _ ⟨x,hx,y,hy,rfl⟩; exact P.H.mul_mem hx hy
        have h := turn_sub A p he
        rw [turn_mul] at h
        exact h ⟨a,ha,b,hb,rfl⟩
      inv_mem' := by
        intro a ha
        have he : (P.H : Set (Array A K))⁻¹ ⊆ (P.H : Set (Array A K)) := fun x hx =>
          (inv_inv x) ▸ P.H.inv_mem (show x⁻¹ ∈ P.H from hx)
        have h := turn_sub A p he
        rw [turn_inv] at h
        exact h (by simpa using ha) }
  closed := turn_closed ..
  diag k U hu := Eventually.of_forall fun _ =>
    ⟨_,⟨_,P.diag k,rfl⟩,mem_of_mem_nhds hu⟩
  steady := steady_turn A _ P.steady

end Stability

open Stability
namespace Cocycle
variable {K : Type} [TopologicalSpace K] [Group K] {Z : Process}
  (α : Cocycle Z K) (A : Register)
variable {G D : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] [Group D]
  {T : G} {φ : D →* G} (C : Corner T Z φ)
variable [CompactSpace K] [T2Space K] [IsTopologicalGroup K] [SecondCountableTopology K]


def seed : Pack A K := ⟨α.H A C,α.h_closed A C,α.h_const A C,α.h_steady A C⟩

theorem fixed_subgroup (hk : NormalNSS K) (x : C.Point) :
    turn A x.p (α.layer A C 1) = α.layer A C 1 ∧
    ∀ᶠ t in baseF x.p, Stability.Carries (α.seed A C) (α.seed A C) (A.changeRows t) := by
  let P := α.seed A C
  have h : turn A (x⁻¹).p ((rotated P x.p).H : Set (Array A K)) = (P.H : Set (Array A K)) := by
    change turn A (x⁻¹).p (turn A x.p (α.layer A C 1)) = α.layer A C 1
    rw [← turn_add A (C.filter_le _) (C.filter_le _),← Corner.prod_p,inv_mul_cancel,
      Corner.one_p,α.layer_idem]
  have he := Stability.fixed P (rotated P x.p) hk (C.filter_le x) rfl h
  exact ⟨congrArg SetLike.coe he.1.symm,he.2⟩

end Cocycle

end RegisterAction

end Katznelson.Lifting
end
