module
public import Revision.FirstRank
public import Katznelson.RotationTest

/-! The rank-one identity and monotonicity of the minimal topological test classes. -/
@[expose] public section
noncomputable section
namespace Katznelson.Drive
open Finset
open Set Filter Topology Function
open TopologicalSpace

def D (n : ℕ) : Set (Set ℕ) :=
  {R | ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    (T : System X), T.Minimal → RankLE n T → T.Recurrent R}

theorem first_class : D 1 = {R | Bohr R} := by
  ext R
  constructor
  · intro h
    apply Rotations.from_test
    intro d _ a
    have hc : CompactSpace (Rotations.carrier a) := Rotations.compact a
    apply h _ (Rotations.dense_minimal (Rotations.generates a))
    apply rank_one (d:=dist)
    exact ⟨(continuous_fst.dist continuous_snd).continuousOn, dist_self,
      fun x y _ => dist_pos.mpr,fun x y _ => dist_comm _ _,
      fun x y z _ _ => dist_triangle x y z,fun i x y _ =>
        dist_add_left (i • Rotations.generator a) x y⟩
  intro h X _ _ _ T hm hr
  exact bohr_rank_one h hm hr

theorem rank_pad {n : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] {T : System X} (hr : RankLE n T) : RankLE (n+1) T := by
  rw [RankLE]
  exact ⟨X,inferInstance,inferInstance,inferInstance,T,id,
    ⟨continuous_id,Function.surjective_id,fun _ _ => rfl,fun _ _ => 0,
      continuousOn_const,fun _ => rfl,fun _ _ h hn => False.elim (hn h),fun _ _ _ => rfl,
      fun _ _ _ _ _ => by norm_num,fun _ _ _ _ => rfl⟩,hr⟩

theorem down (n : ℕ) : D (n+1) ⊆ D n :=
  fun _ h _ _ _ _ T hm hr => h T hm (rank_pad hr)


end Katznelson.Drive
end
