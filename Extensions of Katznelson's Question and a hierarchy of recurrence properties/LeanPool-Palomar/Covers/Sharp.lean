module
public import Revision.JTransfer
public import Revision.Distal
public import Katznelson.CoverTest

/-! Optimality for Theorems B and C, allowing arbitrary signed translates. -/
@[expose] public section
noncomputable section
namespace Katznelson.ShortCover
open Set Drive Rotations Lifting TopologicalSpace

theorem point_rank (n : ℕ) : RankLE n pointAction := by
  induction n with
  | zero => rw [RankLE]; infer_instance
  | succ n ih =>
    rw [RankLE]
    exact ⟨Unit,inferInstance,inferInstance,inferInstance,pointAction,id,
      ⟨continuous_id,Function.surjective_id,fun _ _ => rfl,fun _ _ => 0,
        ⟨continuous_const.continuousOn,fun _ => rfl,fun _ _ h e => (e h).elim,
          fun _ _ _ => rfl,fun _ _ _ _ _ => by simp,fun _ _ _ _ => rfl⟩⟩,ih⟩

theorem torus_rank {n : ℕ} (hn : 0 < n) {d : ℕ} (a : Fin d → Torus) :
    RankLE n (byStep (generator a)) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [RankLE]
    refine ⟨Unit,inferInstance,inferInstance,inferInstance,pointAction,fun _ => (),
      ⟨continuous_const,fun _ => ⟨0,rfl⟩,fun _ _ => rfl,dist,
        ⟨(continuous_fst.dist continuous_snd).continuousOn,fun _ => dist_self _,
          fun _ _ _ h => dist_pos.mpr h,fun _ _ _ => dist_comm _ _,
          fun _ _ _ _ _ => dist_triangle _ _ _,?_⟩⟩,point_rank n⟩
    intro i x y _
    change dist (i • generator a + x) (i • generator a + y) = _
    rw [dist_add_left]

variable {R : Set ℕ}

theorem bohr_of_rank {n : ℕ} (hn : 0 < n)
    (h : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
      (T : System X), T.Minimal → RankLE n T → OpenReturns R T) : Bohr R := by
  apply from_test
  intro d _ a U ho hu
  let _ : CompactSpace (carrier a) := compact a
  obtain ⟨t,ht,hp,x,hx,hq⟩ := h _ (dense_minimal (generates a)) (torus_rank hn a)
    U ho hu 1 (fun _ => id) (fun _ => Witness.Admissible.var) 0
  exact ⟨t,ht,hp,x,hx,hq 0⟩

variable {X : Type} [TopologicalSpace X] [Nonempty X] {T : System X} {U : Set X} {q : ℕ}

theorem optimalB {n : ℕ} (hn : 0 < n)
    (h : ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y]
      (S : System Y), S.Minimal → RankLE n S → OpenReturns R S)
    (hm : ¬ T.Returns R U) (hc : T.Cover q U) : 4 ≤ q := by
  by_contra! hq
  exact hm ((Paper.three_cover T (bohr_of_rank hn h) (show q ≤ 3 by omega)).2 U hc)

theorem optimalC
    (h : ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y]
      (S : System Y), S.Minimal → Distal S → OpenReturns R S)
    (hm : ¬ T.Returns R U) (hc : T.Cover q U) : 4 ≤ q :=
  optimalB (n:=1) Nat.zero_lt_one (fun S he hr => h S he (rank_distal hr)) hm hc

end Katznelson.ShortCover
end
