module
public import Revision.JMesh
public import Revision.JStart

/-! Passage to a chain limit by a countable family with shrinking fiber diameters. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X}
  [Fact (Drive.Distal T)]
namespace Kin
variable (A : Kin T)

open MeasureTheory Lifting

theorem meet_shown (h : T.Minimal) (c : Set (Kin T)) (hs : c ⊆ {B | B.Shown})
    (hc : IsChain (· ≥ ·) c) (b : c) : (meet c).Shown := by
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
  have hs' (i : ℕ) : (B i).Shown := hs (f i).property
  refine .limit _ (fun i => hs' i _ ((π i).ergodic he)) (approximation
    (Y:=Y) (S:=fun i => (B i).run) π he ?_)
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
