module
public import Glasner.Smooth

/-! Descend two copies of the circle map through the join presentation of the three-sphere.
The value on a collapsed coordinate is immaterial, including at each pole. -/
@[expose] public section
noncomputable section
namespace Katznelson.Glasner
open Spin Tower FiniteRotation Sphere Filter Topology

variable {m : ℕ} {δ : ℝ} {A : Blender Bool m δ}

theorem glue_cont (ha : Smooth A) {X : Type} [TopologicalSpace X]
    {w : X → Bool → ℝ} {v : X → Bool → Spin} (hw : Continuous w) (hv : Continuous v)
    (hp : ∀ x, Peaked (w x)) : Continuous fun x => A.g (w x) (v x) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨B,_,hB⟩ := ha _ (half_pos hε)
  have hx := Metric.tendsto_nhds.mp (hw.continuousAt (x := x)) _ B.pos
  have hy := Metric.tendsto_nhds.mp (hv.continuousAt (x := x)) _ B.pos
  filter_upwards [hx,hy] with y hw' hv'
  rw [← hB]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  simpa using B.ok 0 _ _ _ _ (hp x) (hp y)
    (fun i => by rw [← Real.dist_eq]; exact (dist_le_pi_dist _ _ i).trans hw'.le)
    (fun i _ _ => by simpa using (dist_le_pi_dist _ _ i).trans hv'.le)

theorem glue_eq (ha : Smooth A) {w : Bool → ℝ} (hp : Peaked w)
    {v u : Bool → Spin} (hv : ∀ i, 0 < w i → u i = v i) :
    A.g w u = A.g w v := by
  by_contra hn
  have hd := dist_pos.mpr hn
  obtain ⟨B,_,hB⟩ := ha _ (half_pos hd)
  have he := B.ok 0 _ _ v u hp hp (fun i => by simpa using B.pos.le)
    (fun i hi _ => by simpa [hv i hi] using B.pos.le)
  rw [hB,twist_zero,one_mul] at he
  exact (half_lt_self hd).not_ge he

def weights (x : Params) (i : Bool) :=
  if i then clamp (2*x.1.val) else clamp (2*(1-x.1.val))

theorem peaked (x : Params) : Peaked (weights x) := by
  refine ⟨fun i => by cases i <;> exact clamp_mem _,?_⟩
  rcases le_total (1/2 : ℝ) x.1.val with h|h
  · exact ⟨true,min_eq_left (le_max_of_le_right (by linarith))⟩
  exact ⟨false,min_eq_left (le_max_of_le_right (by linarith))⟩

def points (H : Torus → Spin) (x : Params) (i : Bool) :=
  if i then H x.2.2 else H x.2.1

theorem glue (ha : Smooth A) {H : Torus → Spin} (hH : Continuous H) :
    ∃ P : Spin → Spin, Continuous P ∧ ∀ x, P (flatten x) = A.g (weights x) (points H x) := by
  apply compact_descent flatten_cont flatten_onto
  · refine glue_cont ha ?_ ?_ peaked
    · apply continuous_pi
      intro i
      cases i <;> simp only [weights,Bool.false_eq_true,↓reduceIte,clamp] <;> fun_prop
    apply continuous_pi
    intro i
    cases i
    · exact hH.comp continuous_snd.fst
    exact hH.comp continuous_snd.snd
  intro x y he
  obtain ⟨ht,hu,hv⟩ := flatten_fiber _ _ he
  have hw : weights y = weights x := by unfold weights; rw [ht]
  rw [hw]
  apply glue_eq ha (peaked x)
  intro i hi
  cases i
  · exact congrArg H (hu (fun hx => by norm_num [weights,clamp,hx] at hi))
  exact congrArg H (hv (fun hx => by norm_num [weights,clamp,hx] at hi))

end Katznelson.Glasner
end
