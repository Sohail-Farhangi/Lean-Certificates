module
public import Revision.Unique
public import Katznelson.Equicontinuity

/-! Topological distal rank via successive isometric extensions. Distances off the fiber relation play no role. -/
@[expose] public section
noncomputable section
namespace Katznelson.Drive
open Finset
open scoped Tower.Chain
open Set TopologicalSpace Filter Topology


variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

structure RelativeMetric (T : System X) (π : X → Y) (d : X → X → ℝ) : Prop where
  cont : ContinuousOn (Function.uncurry d) {p : X × X | π p.1 = π p.2}
  self : ∀ x, d x x = 0
  pos : ∀ x y, π x = π y → x ≠ y → 0 < d x y
  symm : ∀ x y, π x = π y → d x y = d y x
  triangle : ∀ x y z, π x = π y → π y = π z → d x z ≤ d x y + d y z
  isom : ∀ i x y, π x = π y → d (T i x) (T i y) = d x y

def IsoOver (T : System X) (S : System Y) (π : X → Y) : Prop :=
  Continuous π ∧ Function.Surjective π ∧ (∀ i x, π (T i x) = S i (π x)) ∧
    ∃ d, RelativeMetric T π d

/-- At most n steps ending at a point. Identity factors allow padding. -/
def RankLE : ℕ → {Z : Type} → [TopologicalSpace Z] → System Z → Prop
  | 0, Z, _, _ => Subsingleton Z
  | n+1, Z, _, T => ∃ (B : Type) (_ : TopologicalSpace B) (_ : CompactSpace B)
      (_ : MetrizableSpace B) (S : System B) (π : Z → B),
      IsoOver T S π ∧ RankLE n S

def ExactRank (n : ℕ) (T : System X) := RankLE n T ∧ (n ≠ 0 → ¬ RankLE (n-1) T)

def pointAction : System Unit where
  run _ := id
  zero _ := rfl
  add _ _ _ := rfl
  cont _ := continuous_id

theorem rank_one [Nonempty X] {T : System X} {d : X → X → ℝ}
    (h : RelativeMetric T (fun _ => ()) d) : RankLE 1 T := by
  rw [RankLE]
  exact ⟨Unit,inferInstance,inferInstance,inferInstance,pointAction,fun _ => (),
    ⟨continuous_const,fun _ => ⟨Classical.arbitrary X,rfl⟩,fun _ _ => rfl,d,h⟩,
    by rw [RankLE]; infer_instance⟩

theorem coord_rank (P : Periods) : RankLE 1 P.shift := by
  let _ := metrizableSpaceMetric P.Base
  let a : C(P.Base × P.Base,P.Base) := ⟨fun z => z.1+z.2,continuous_fst.add continuous_snd⟩
  let E := a.curry
  have inj : Function.Injective E := by
    intro x y h
    have ht : x + 0 = y + 0 := congrArg (fun f : C(P.Base,P.Base) => f 0) h
    simpa using ht
  have hl (t x y : P.Base) : dist (E (t+x)) (E (t+y)) ≤ dist (E x) (E y) := by
    apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro z
    change dist (t+x+z) (t+y+z) ≤ _
    rw [add_comm t x,add_assoc,add_comm t y,add_assoc]
    exact ContinuousMap.dist_apply_le_dist (f:=E x) (g:=E y) (t+z)
  apply rank_one (d:=fun x y => dist (E x) (E y))
  refine ⟨((E.continuous.comp continuous_fst).dist (E.continuous.comp continuous_snd)).continuousOn,
    fun _ => dist_self _, fun x y _ h => dist_pos.mpr (inj.ne h),fun _ _ _ => dist_comm _ _,
    fun _ _ _ _ _ => dist_triangle _ _ _,fun i x y _ => ?_⟩
  exact le_antisymm (hl (P.point i) x y) (by
    simpa only [neg_add_cancel_left] using! hl (-P.point i) (P.point i + x) (P.point i + y))

end Katznelson.Drive
end
