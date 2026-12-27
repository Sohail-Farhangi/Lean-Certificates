module
public import Revision.XJEllis
public import Revision.XEDepth

/-! Only continuity of right translation is built into the ambient group. Closed central subgroups act continuously. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression

class Right (G : Type) [Group G] [TopologicalSpace G] : Prop where
  shift (g : G) : Continuous fun u => u*g

variable {G : Type} [Group G] [TopologicalSpace G] [Right G]
instance onGroup (H : Subgroup G) : Right H where
  shift x := ((Right.shift x.val).comp continuous_subtype_val).subtype_mk _

instance onPower {I : Type} : Right (I → G) where
  shift f := continuous_pi fun i => (Right.shift (f i)).comp (continuous_apply _)

instance onFactor (N : Subgroup G) [N.Normal] : Right (G ⧸ N) where
  shift x := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    rw [(QuotientGroup.isQuotientMap_mk N).continuous_iff]
    exact QuotientGroup.continuous_mk.comp (Right.shift g)

variable [CompactSpace G] [T2Space G]
theorem joint (H : Subgroup G) (hc : IsClosed (H : Set G))
    (h : ∀ a ∈ H, ∀ g, Commute a g) :
    Continuous fun a : H × G => (a.1 : G) * a.2 := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hc.isCompact
  have he (a : H) : Continuous (fun x : G => a.val * x) :=
    (Right.shift a.val).congr fun x => (h _ a.property x).symm.eq
  have : SeparatelyContinuousMul H :=
    ⟨fun {a} => ((he a).comp continuous_subtype_val).subtype_mk _,fun {a} => Right.shift a⟩
  apply JointContinuity.ellis (R:=fun a : H => fun x : G => a.val*x) he
  · exact fun x => (Right.shift x).comp continuous_subtype_val
  · exact one_mul
  · exact fun a b x => mul_assoc a.val b.val x


end Katznelson.RightGroup
end
