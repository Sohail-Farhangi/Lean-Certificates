module
public import Revision.UConj
public import Revision.UEOne

/-! Coordinate residuals of subgroups containing all constant configurations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Stability
variable {I K : Type} [TopologicalSpace K] [Group K]

def Diagonal (H : Subgroup (I → K)) := ∀ k : K, (fun _ => k) ∈ H

def Projected (F : Set I) (x : I → K) (H : Subgroup (I → K)) :=
  ∃ y ∈ H, ∀ i ∈ F, x i = y i

def obey (F : Set I) (i : I) (H : Subgroup (I → K)) (x : I → K) :=
  ∃ y ∈ H, y i = 1 ∧ ∀ a ∈ F, x a = y a

def residual (F : Set I) (i : I) (H V : Subgroup (I → K)) : Subgroup K where
  carrier := {k | ∃ x ∈ V, obey F i H x ∧ x i = k}
  one_mem' := ⟨1,V.one_mem,⟨1,H.one_mem,rfl,fun _ _ => rfl⟩,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨x,hx,⟨a,ha,ha',ea⟩,rfl⟩ ⟨y,hy,⟨b,hb,hb',eb⟩,rfl⟩
    exact ⟨x*y,V.mul_mem hx hy,⟨a*b,H.mul_mem ha hb,by simp [ha',hb'],
      fun j hj => congrArg₂ (· * ·) (ea j hj) (eb j hj)⟩,rfl⟩
  inv_mem' := by
    rintro _ ⟨x,hx,⟨a,ha,ha',ea⟩,rfl⟩
    exact ⟨x⁻¹,V.inv_mem hx,⟨a⁻¹,H.inv_mem ha,by simp [ha'],
      fun j hj => congrArg Inv.inv (ea j hj)⟩,rfl⟩

abbrev lastGroup (F : Set I) (i : I) (H : Subgroup (I → K)) := residual F i H H

omit [TopologicalSpace K] in
theorem last_iff {F : Set I} {i : I} {H : Subgroup (I → K)} {k : K} :
    k ∈ lastGroup F i H ↔ ∃ z ∈ H, (∀ j ∈ F, z j = 1) ∧ z i = k := by
  constructor
  · rintro ⟨x,hx,⟨a,ha,ha',ea⟩,rfl⟩
    exact ⟨x*a⁻¹,H.mul_mem hx (H.inv_mem ha),fun j hj => by simp [ea j hj],
      by simp [ha']⟩
  rintro ⟨z,hz,hz',rfl⟩
  exact ⟨z,hz,⟨1,H.one_mem,rfl,hz'⟩,rfl⟩

omit [TopologicalSpace K] in
theorem normal_last (F : Set I) (i : I) {H : Subgroup (I → K)}
    (h : Diagonal H) : (lastGroup F i H).Normal := by
  constructor
  intro n hn g
  obtain ⟨x,hx,he,rfl⟩ := last_iff.mp hn
  exact last_iff.mpr ⟨_,H.mul_mem (H.mul_mem (h g) hx) (H.inv_mem (h g)),fun j hj =>
    by simp [he j hj],rfl⟩

variable [CompactSpace K] [T2Space K]
theorem isClosed_setOf_forall' {X : Type} {B : Sort*} [TopologicalSpace X] {P : X → B → Prop}
    (h : ∀ b, IsClosed {x | P x b}) : IsClosed {x | ∀ b, P x b} := by
  simp only [Set.ofPred_forall]; exact isClosed_iInter h

theorem obey_closed (F : Set I) (i : I) {H : Subgroup (I → K)}
    (h : IsClosed (H : Set (I → K))) : IsClosed {x | obey F i H x} := by
  let E := {z : (I → K) × (I → K) | z.2 ∈ H ∧ z.2 i = 1 ∧ ∀ a ∈ F, z.1 a = z.2 a}
  have he : IsClosed E := by
    have h₁ : IsClosed {z : (I → K) × (I → K) | z.2 ∈ H} :=
      h.preimage (show Continuous (fun z : (I → K) × (I → K) => z.2) from continuous_snd)
    have h₂ : IsClosed {z : (I → K) × (I → K) | z.2 i = 1} :=
      isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const
    have h₃ : IsClosed {z : (I → K) × (I → K) | ∀ a ∈ F, z.1 a = z.2 a} := by
      refine isClosed_setOf_forall' fun a => isClosed_setOf_forall' fun _ => ?_
      exact isClosed_eq ((continuous_apply a).comp continuous_fst) ((continuous_apply a).comp continuous_snd)
    exact h₁.inter (h₂.inter h₃)
  have hs : {x | obey F i H x} = Prod.fst '' E := by
    ext x
    constructor
    · rintro ⟨y,h1,h2,h3⟩; exact ⟨(x,y),⟨h1,h2,h3⟩,rfl⟩
    rintro ⟨⟨x,y⟩,⟨h1,h2,h3⟩,rfl⟩; exact ⟨y,h1,h2,h3⟩
  rw [hs]
  exact (he.isCompact.image continuous_fst).isClosed

theorem last_closed (F : Set I) (i : I) {H : Subgroup (I → K)}
    (h : IsClosed (H : Set (I → K))) : IsClosed (lastGroup F i H : Set K) := by
  have he : (lastGroup F i H : Set K) = (fun x : I → K => x i) '' ((H : Set (I → K)) ∩ {x | obey F i H x}) := by
    ext k
    constructor
    · rintro ⟨x,hx,he,rfl⟩; exact ⟨x,⟨hx,he⟩,rfl⟩
    rintro ⟨x,⟨hx,he⟩,rfl⟩; exact ⟨x,hx,he,rfl⟩
  rw [he]
  exact ((h.inter (obey_closed F i h)).isCompact.image (continuous_apply i)).isClosed




def NormalNSS (K : Type) [TopologicalSpace K] [Group K] :=
  ∀ N : Subgroup K, IsClosed (N : Set K) → N.Normal →
  ∃ U : Set K, IsOpen U ∧ (N : Set K) ⊆ U ∧
    ∀ L : Subgroup K, (L : Set K) ⊆ U → L ≤ N

omit [TopologicalSpace K] [CompactSpace K] [T2Space K] in
theorem lift_last {F : Set I} {i : I} {H V : Subgroup (I → K)}
    (hv : Diagonal V) (hh : Diagonal H)
    (he : residual F i H V ≤ lastGroup F i H)
    {x : I → K} (hx : x ∈ V) (hp : Projected F x H) :
    Projected (insert i F) x H := by
  obtain ⟨y,hy,hxy⟩ := hp
  have he' : (y i)⁻¹ * x i ∈ residual F i H V :=
    ⟨_,V.mul_mem (hv _) hx,⟨_,H.mul_mem (hh _) hy,by simp,
      fun j hj => congrArg ((y i)⁻¹ * ·) (hxy _ hj)⟩,rfl⟩
  obtain ⟨z,hz,hf,hi⟩ := last_iff.mp (he he')
  refine ⟨_,H.mul_mem hy hz,?_⟩
  intro j hj
  rcases hj with rfl|hj
  · simp [hi]
  simp [hf _ hj,hxy _ hj]


end Stability

end RegisterAction

end Katznelson.Lifting
end
