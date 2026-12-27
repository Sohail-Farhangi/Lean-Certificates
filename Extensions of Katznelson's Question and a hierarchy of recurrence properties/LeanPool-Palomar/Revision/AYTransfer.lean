module
public import Revision.AYCount

/-! From a positive ordinary mean, the concentrated weights give arbitrarily late simultaneous returns in the same set S. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight
namespace Positive
def RecurrenceInput (Z : Process) :=
  ∀ A, Z.Pos A → ∀ F, JointRoot F → ∃ c : ℝ, 0 < c ∧
    Tendsto (fun m => (block m).avg (fun n => Z.μ.real (events Z A F n))) atTop (𝓝 c)

variable {Z : Process} {A : Set Z.Y} {F : List Poly}
theorem selected (h : Z.Pos A) {α : Weight}
    (ht : 0 < Signal.value Z (α.avg (product h (0::F)).x)) :
    ∃ i, Z.Pos (events Z A F (α.t i)) := by
  by_contra hn
  have he (i : α.I) : Signal.value Z ((product h (0::F)).x (α.t i)) ≤ 0 := by
    rw [measure]
    have hz : Z.μ (events Z A F (α.t i)) = 0 :=
      not_lt.mp (fun h' => hn ⟨i,events_m h _ _,h'⟩) |>.antisymm bot_le
    simp [Measure.real,hz]
  have hu := α.monotone (f:=fun n => Signal.value Z ((product h (0::F)).x n))
    (g:=fun _ => 0) he
  rw [Weight.avg_const] at hu
  exact ht.not_ge (by simpa only [Weight.avg,map_sum,map_smul] using hu)

theorem transfer {X : Set ZeroCase.Ω} (C : ZeroCase.Record X) {P : Process → Prop}
    (hm : Placement P (returns C)) (hp : P Z) (hi : RecurrenceInput Z)
    (h : Z.Pos A) (hf : JointRoot F) (L : ℕ) :
    ∃ t ∈ C.S, L < t ∧ Z.Pos (events Z A F (t:ℤ)) := by
  let w := product h (0::F)
  obtain ⟨g,hh,hw⟩ := hm (κ:=Unit) (Y:=fun _ => Z) (fun _ => hp) (fun _ => w)
  obtain ⟨c,hc,he⟩ := hi A h F hf
  have hl : Tendsto (fun m => (block m).avg (fun n => Z.μ.real (events Z A F n)))
      atTop (𝓝 (Signal.value Z (g ()))) := by
    refine ((Signal.value Z).continuous.tendsto _ |>.comp (hh ()).tendsto).congr'
      (Eventually.of_forall fun m => ?_)
    simp only [comp_apply,Weight.avg,map_sum,map_smul,w,measure]
  rw [tendsto_nhds_unique he hl] at hc
  obtain ⟨δ,hδ,hu⟩ := Metric.mem_nhds_iff.mp
    ((Signal.value Z).continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hc))
  obtain ⟨α,ha,hb⟩ := hw 1 L δ hδ
  obtain ⟨i,hp⟩ := selected (F:=F) (α:=α) h (hu (Metric.mem_ball.mpr (hb ())))
  obtain ⟨v,hv,hv'⟩ := ha i
  obtain ⟨hS,hT⟩ := inside C hv
  refine ⟨_,hS,by omega,?_⟩
  change 1+v = α.t i at hv'
  rwa [Int.toNat_of_nonneg (by omega),hv']
end Positive

end Katznelson.Lifting.Averaging
end
