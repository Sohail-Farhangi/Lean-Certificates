module
public import Revision.TMask
public import Revision.TDist

/-! The actual topological rank bound, by induction on prefix factors. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


variable {n k : ℕ} {g : Motion (X n)} {d : Base}
    {Y : Type} [TopologicalSpace Y] {S : System Y}

structure Model (g : Motion (X n)) (k : ℕ) (S : System Y) where
  p : X n → Y
  r : Y → X n
  cont : Continuous p
  sec : Continuous r
  pair : ∀ x y, p x = p y ↔ Agree k x y
  right : ∀ y, p (r y) = y
  link : ∀ j x, p ((g^j).home x) = S j (p x)

def zoom (h : Tri g d) (k : ℕ) : Model g k (lower h k) :=
  ⟨take k,Subtype.val,take_cont k,continuous_subtype_val,fun _ _ => take_eq,take_val,
    fun j x => (recorded h k j x).symm⟩

theorem Model.move (C : Model g k S) (j : ℤ) (a : Y) :
    Agree k (C.r (S j a)) ((g^j).home (C.r a)) :=
  (C.pair _ _).mp (by rw [C.link,C.right,C.right])

theorem Model.splits (C : Model g k S) (x : X n) :
    Agree k (C.r (C.p x)) x := (C.pair _ _).mp (C.right _)

theorem Model.step (C : Model g (k+1) S) (h : Tri g d) (hk : k < n) :
    IsoOver S (lower h k) (fun a => take k (C.r a)) := by
  let i : Fin n := ⟨k,hk⟩
  let f (x : Y) := rightMap ((C.r x).2 i)
  have hc : Continuous f := rightMap.continuous.comp
    ((continuous_apply i).comp C.sec.snd)
  refine ⟨(take_cont k).comp C.sec,fun z => ⟨C.p z.val,?_⟩,fun j x => ?_,
    fun x y => dist (f x) (f y),
    (show Continuous (fun p : Y × Y => dist (f p.1) (f p.2)) from
      (hc.comp continuous_fst).dist (hc.comp continuous_snd)).continuousOn,
    fun _ => dist_self _,fun x y he hn => ?_,fun _ _ _ => dist_comm _ _,
    fun _ _ _ _ _ => dist_triangle _ _ _,fun j x y he => ?_⟩
  · exact (take_eq.mpr ((C.splits z.val).down (by omega : k ≤ k+1))).trans (take_val z)
  · exact (take_eq.mpr ((C.move j x).down (by omega : k ≤ k+1))).trans (recorded h k j _).symm
  · apply dist_pos.mpr
    intro ht
    have ha := take_eq.mp he
    have hp : Agree (k+1) (C.r x) (C.r y) := by
      refine ⟨ha.1,fun t h' => ?_⟩
      by_cases hi : t.val = k
      · rw [show t = i from Fin.ext hi]; exact right_inj ht
      exact ha.2 t (by omega)
    exact hn (by simpa [C.right] using (C.pair _ _).mpr hp)
  · apply right_isom
    rw [(C.move j x).2 i (Nat.lt_succ_self _),(C.move j y).2 i (Nat.lt_succ_self _)]
    exact (h.zpow j).2 _ _ _ (take_eq.mp he)

theorem stage_rank (h : Tri g d) (hk : k ≤ n) (C : Model g k S) : RankLE (k+1) S := by
  induction k generalizing Y with
  | zero =>
    let _ : Nonempty Y := ⟨C.p (0,1)⟩
    apply root_rank _ C.sec.fst
    · intro x y e
      have ha := (C.pair (C.r x) (C.r y)).mpr ⟨e,fun _ hi => by omega⟩
      simpa [C.right] using ha
    exact fun j => ⟨j • d,fun x => (C.move j x).1.trans ((h.zpow j).1 _)⟩
  | succ k ih =>
    rw [RankLE]
    exact ⟨Trunc n k,inferInstance,inferInstance,inferInstance,lower h k,_,C.step h hk,
      ih (by omega) (zoom h k)⟩

theorem rank (h : Tri g d) : RankLE (n+1) (Paper.action g.home) := by
  apply stage_rank h le_rfl
  refine ⟨id,id,continuous_id,continuous_id,fun x y => ?_,fun _ => rfl,fun _ _ => rfl⟩
  exact ⟨fun e => ⟨congrArg Prod.fst e,fun i _ => congrArg (fun z : X n => z.2 i) e⟩,
    fun h => Prod.ext h.1 (funext fun i => h.2 i i.isLt)⟩

end Katznelson.Stack
end
