module
public import Revision.XIJGenerate

/-! Countable directed joins of the actual topological factors are sufficient at every limit. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace


variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X}
  [Fact (Drive.Distal T)]
namespace Kin
variable (A : Kin T)

open MeasureTheory Lifting

def Joined : Prop :=
  ∀ [_m : MeasurableSpace A.Out] [BorelSpace A.Out] (μ : ProbabilityMeasure A.Out)
    (he : A.run.ErgodicLaw μ), JoinedTower (measured he.1)

theorem joined_next (h : T.Minimal) (hs : A.Joined) (g : A.Gauge) : g.fine.Joined := by
  intro m _ μ he
  let _ := g.fine.met h
  let _ := A.met h
  let _ := metrizableSpaceMetric g.fine.Out
  let : Fact (Drive.Distal g.fine.run) := ⟨g.fine.distal h⟩
  let : MeasurableSpace A.Out := borel _
  let : BorelSpace A.Out := ⟨rfl⟩
  obtain ⟨hp,ho,hc,d,hd⟩ := g.isoOver h
  obtain ⟨x,_⟩ := (ae_of_all (μ : Measure g.fine.Out) (fun _ => trivial)).exists
  let a : Frames.Data g.fine.run A.run := ⟨g.between,hp,ho,hc,d,hd,x⟩
  have hh := a.factor.ergodic he
  exact .step (hs _ hh)
    (pair_ergodic hh) ⟨a.π,⟨a.hp.measurable,rfl⟩,fun j => Eventually.of_forall (a.commute j)⟩
    (a.based_step (g.fine.factor.minimal h) he)


omit [CompactSpace X] [Fact (Drive.Distal T)] in
theorem joined_start : (all T).Joined := by
  intro _ _ μ he
  apply JoinedTower.point
  change Subsingleton (all T).Out
  constructor
  intro x y
  obtain ⟨u,rfl⟩ := (all T).onto x
  obtain ⟨v,rfl⟩ := (all T).onto y
  exact ((all T).same _ _).mpr trivial

theorem joined_last (h : T.Minimal) (hm : Minimal Joined A) : Injective A.send := by
  intro x y he
  have hr := (A.same x y).mp he
  by_contra hn
  obtain ⟨D⟩ := A.device h hr hn
  let g := D.result h
  have hl : g.fine ≤ A := fun _ _ hh => hh.1
  have hh := hm.2 (A.joined_next h hm.1 g) hl
  obtain ⟨u,v,h1,h2⟩ := g.sep
  exact h2.ne' (hh u v h1).2


theorem joined_meet (h : T.Minimal) (c : Set (Kin T)) (hs : c ⊆ {B | B.Joined})
    (hc : IsChain (· ≥ ·) c) (b : c) : (meet c).Joined := by
  intro m _ μ he
  let Q := meet c
  let _ := Q.met h
  let _ := metrizableSpaceMetric Q.Out
  let d := fun p : X × X => dist (Q.send p.1) (Q.send p.2)
  have hd : Continuous d := (Q.cont.comp continuous_fst).dist (Q.cont.comp continuous_snd)
  have hz : ∀ x y, Q.r x y → d (x,y) = 0 :=
    fun x y hxy => dist_eq_zero.mpr ((Q.same _ _).mpr hxy)
  choose f hf using fun n : ℕ => mesh hc b d hd hz
    (show (0:ℝ) < 1/((n:ℝ)+1) by positivity)
  let B := fun i => (f i).val
  let Y := fun i => (B i).Out
  let : ∀ i, T2Space (Y i) := fun i => (B i).haus h
  let : ∀ i, MeasurableSpace (Y i) := fun i => borel _
  let : ∀ i, BorelSpace (Y i) := fun i => ⟨rfl⟩
  let π : ∀ i, Factor Q.run (B i).run := fun i => Q.toCoarse (small (f i))
  have hs' (i : ℕ) : (B i).Joined := hs (f i).property
  refine Lifting.Ordered.generated_tower (Y:=Y) (S:=fun i => (B i).run) π he
    (fun i => hs' i _ ((π i).ergodic he)) ?_ ?_
  · intro i j
    have hm (a b : ℕ) (hr : B a ≤ B b) :
        ∃ v : Y a → Y b, Measurable v ∧ ∀ x, v ((π a).f x) = (π b).f x := by
      refine ⟨((B a).toCoarse hr).f,((B a).toCoarse hr).cont.measurable,?_⟩
      intro x
      obtain ⟨y,rfl⟩ := Q.onto x
      rfl
    rcases hc.total (f i).property (f j).property with hij | hji
    · exact ⟨j,hm j i hij,hm j j le_rfl⟩
    exact ⟨i,hm i i le_rfl,hm i j hji⟩
  intro K L hk hl hkl
  by_cases hn : (K ×ˢ L).Nonempty
  case neg => exact ⟨0,fun x hx y hy _ => hn ⟨(x,y),hx,hy⟩⟩
  obtain ⟨⟨a,b⟩,hab,hmin⟩ := (hk.prod hl).exists_isMinOn hn
    (show Continuous (fun p : Q.Out × Q.Out => dist p.1 p.2) from
      continuous_fst.dist continuous_snd).continuousOn
  have hab' : 0 < dist a b := dist_pos.mpr fun h' => Set.disjoint_left.mp hkl hab.1 (h' ▸ hab.2)
  obtain ⟨n,hn'⟩ := exists_nat_one_div_lt hab'
  refine ⟨n,fun x hx y hy hxy => ?_⟩
  obtain ⟨u,rfl⟩ := Q.onto x
  obtain ⟨v,rfl⟩ := Q.onto y
  have hh : dist a b ≤ d (u,v) := hmin (show (Q.send u,Q.send v) ∈ K ×ˢ L from ⟨hx,hy⟩)
  exact (hf n u v (((B n).same u v).mp hxy)).not_ge (hn'.le.trans hh)

end Kin




end Katznelson.Hull
end
