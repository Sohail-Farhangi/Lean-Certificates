module
public import Szemeredi.GraphGenerator

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Weak limits of uniformly bounded vectors -/
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {I : Type*} {L : Filter I} {u : I → E} {v : E}

theorem closed_weak_test {c : ℝ} (hc : 0 < c) (hu : ∀ i, ‖u i‖ ≤ c) (hv : ‖v‖ ≤ c) :
    IsClosed {x | Tendsto (fun i => ⟪x,u i⟫) L (𝓝 ⟪x,v⟫)} := by
  apply isClosed_of_closure_subset
  intro x hx
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx (ε/3/c) (by positivity)
  have h (z : E) (hz : ‖z‖ ≤ c) : dist ⟪x,z⟫ ⟪y,z⟫ < ε/3 := by
    rw [Real.dist_eq,← inner_sub_left]
    rw [dist_eq_norm] at hxy
    exact (abs_real_inner_le_norm _ _).trans_lt ((mul_le_mul_of_nonneg_left hz
      (norm_nonneg _)).trans_lt ((lt_div_iff₀ hc).mp hxy))
  filter_upwards [Metric.tendsto_nhds.mp hy (ε/3) (by positivity)] with i hi
  have h1 := dist_triangle ⟪x,u i⟫ ⟪y,u i⟫ ⟪x,v⟫
  have h2 := dist_triangle ⟪y,u i⟫ ⟪y,v⟫ ⟪x,v⟫
  rw [dist_comm ⟪y,v⟫ ⟪x,v⟫] at h2
  linarith [h _ (hu i),h _ hv]

variable {X : Type*} [MeasurableSpace X] {C : Set (Set X)}
    {μ : ProbabilityMeasure X}

theorem Generator.weak (h : Generator C) {f : I → Hilb μ} {g : Hilb μ}
    {c : ℝ} (hc : 0 < c) (hf : ∀ i, ‖f i‖ ≤ c) (hg : ‖g‖ ≤ c)
    (hm : ∀ A, ∀ ha : A ∈ C, Tendsto (fun i => ⟪mark μ (h.meas ha),f i⟫) L
      (𝓝 ⟪mark μ (h.meas ha),g⟫)) (x : Hilb μ) :
    Tendsto (fun i => ⟪x,f i⟫) L (𝓝 ⟪x,g⟫) := by
  refine h.induct μ (P := fun x => Tendsto (fun i => ⟪x,f i⟫) L (𝓝 ⟪x,g⟫))
    hm ?_ ?_ (closed_weak_test hc hf hg) x
  · intro v w hv hw
    simp only [inner_add_left]
    exact hv.add hw
  · intro a v hv
    simp only [real_inner_smul_left]
    exact tendsto_const_nhds.mul hv

end Szemeredi.Graph
