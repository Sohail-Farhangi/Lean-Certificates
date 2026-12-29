module
public import Revision.YBJoint
public import Covers.Inside

/-! Section 21.5 with the window centered on the fifth power, taking its precision into account. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Positive
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight Joining Hull Drive
open ZeroCase.Clock ShortCover
variable {Z : Process} {A : Set Z.Y} {F : List Poly}
theorem send_five {X : Set ZeroCase.Ω} (C : ZeroCase.Record X)
    (p : C(Spin,Spin)) (M : Margin) {P : Process → Prop}
    (hm : Placement P (returns C)) (hp : P Z) (h : Z.Pos A)
    (hi : ∃ c : ℝ, 0 < c ∧ Tendsto
      (fun m => (block m).avg (fun n => Z.μ.real (events Z A F n))) atTop (𝓝 c)) (L : ℕ) :
    ∃ t ∈ times C p M, L < t ∧ Z.Pos (events Z A F (t:ℤ)) := by
  let w := product h (0::F)
  obtain ⟨g,hh,hw⟩ := hm (κ:=Unit) (Y:=fun _ => Z) (fun _ => hp) (fun _ => w)
  obtain ⟨c,hc,he⟩ := hi
  have hl : Tendsto (fun m => (block m).avg (fun n => Z.μ.real (events Z A F n)))
      atTop (𝓝 (Signal.value Z (g ()))) := by
    refine ((Signal.value Z).continuous.tendsto _ |>.comp (hh ()).tendsto).congr'
      (Eventually.of_forall fun m => ?_)
    simp only [comp_apply,Weight.avg,map_sum,map_smul,w,measure]
  rw [tendsto_nhds_unique he hl] at hc
  obtain ⟨δ,hδ,hu⟩ := Metric.mem_nhds_iff.mp
    ((Signal.value Z).continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hc))
  obtain ⟨k,hk⟩ := late C p M
  obtain ⟨α,ha,hb⟩ := hw 5 (L+k) δ hδ
  obtain ⟨i,hp⟩ := selected (F:=F) (α:=α) h (hu (Metric.mem_ball.mpr (hb ())))
  obtain ⟨v,hv,hv'⟩ := ha i
  obtain ⟨hS,hT⟩ := hk (L+k) (by omega) v hv
  refine ⟨_,hS,by omega,?_⟩
  change 5+v = α.t i at hv'
  rwa [Int.toNat_of_nonneg (by omega),hv']

theorem near_five {X : Set ZeroCase.Ω} (C : ZeroCase.Record X)
    (p : C(Spin,Spin)) (M : Margin) {F : List Poly} (hf : Near F) : Works (times C p M) F := by
  intro Y τ hc hy T ht hd U ho hn L
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have : Nonempty Y := hn.to_subtype.map Subtype.val
  obtain ⟨μ,he⟩ := T.ergodic_exists
  have hp : Host (measured he.1) := ⟨Y,τ,hc,hy,‹_›,‹_›,T,μ,he,ht,hd,rfl⟩
  obtain ⟨J,h⟩ := realize (measured he.1)
  have hu := positive_open ht he.1 ho hn
  have hh := hf he ht hd J h U ho hn
  obtain ⟨t,hS,hL,_,hv⟩ := send_five (F:=F) C p M (proposition21_1 (windows C)) hp hu
    ⟨_,ENNReal.toReal_pos hh.ne' (measure_ne_top _ _),box_law hu h F⟩ L
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hv.ne'
  exact ⟨t,hS,hL,x,hx⟩

end Katznelson.Lifting.Averaging.Positive
end
