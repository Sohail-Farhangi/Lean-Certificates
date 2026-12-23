module
public import Witness.Weighted
/-! Extending a weak operator limit off a generating family. -/
@[expose] public section
noncomputable section
namespace Witness
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

theorem point_limit_closed {H α : Type*} [NormedAddCommGroup H] {l : Filter α}
    {f : α → H → ℂ} {g : H → ℂ} {M : ℝ} (hm : 0 ≤ M)
    (hf : ∀ i x y, dist (f i x) (f i y) ≤ M * dist x y)
    (hg : Continuous g) :
    IsClosed {x | Tendsto (fun i => f i x) l (𝓝 (g x))} := by
  apply isClosed_of_closure_subset
  intro x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := x)) _ h3
  obtain ⟨y,hy,he⟩ := Metric.mem_closure_iff.mp hx (min δ (ε/3/(M+1))) (by positivity)
  have h1 := hd (x := y) (by rw [dist_comm]; exact (lt_min_iff.mp he).1)
  have h2 := (lt_div_iff₀ (by positivity : 0 < M+1)).mp (lt_min_iff.mp he).2
  filter_upwards [Metric.tendsto_nhds.mp hy _ h3] with i hi
  have ha := dist_triangle (f i x) (f i y) (g x)
  have hb := dist_triangle (f i y) (g y) (g x)
  linarith [hf i x y,(show 0 ≤ dist x y from dist_nonneg)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (U : Rep H) (V : H ≃ₗᵢ[ℂ] H) (S : Set ℕ)

def Corr (x y : H) := Tendsto (fun g => ⟪x,U g y⟫_ℂ) (times S)
    (𝓝 ⟪x,V (average U y)⟫_ℂ)

theorem average_cont : Continuous (average U) := by
  unfold average
  fun_prop

theorem corr_left (y : H) : IsClosed {x | Corr U V S x y} := by
  unfold Corr
  refine point_limit_closed (f := fun i x => ⟪x,U i y⟫_ℂ) (norm_nonneg y) ?_
    (continuous_id.inner continuous_const)
  intro i x x'
  rw [dist_eq_norm,← inner_sub_left,dist_eq_norm,mul_comm,← (U i).norm_map y]
  exact norm_inner_le_norm _ _

theorem corr_right (x : H) : IsClosed {y | Corr U V S x y} := by
  unfold Corr
  refine point_limit_closed (f := fun i y => ⟪x,U i y⟫_ℂ) (norm_nonneg x) ?_
    (continuous_const.inner (V.continuous.comp (average_cont U)))
  intro i y y'
  rw [dist_eq_norm,← inner_sub_right,← (U i).isometry.dist_eq y y',dist_eq_norm]
  exact norm_inner_le_norm _ _

theorem average_add (x y : H) : average U (x+y) = average U x + average U y := by
  simp only [average,map_add,smul_add]
  abel

theorem extend_corr {X D : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {q : ℕ → X → D} (hq : Exhausts q) (U : Rep (Lp ℂ 2 μ))
    (V : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) {S : Set ℕ}
    (h : ∀ A B (ha : A ∈ cylinders q) (hb : B ∈ cylinders q) (a b : ℂ),
      Corr U V S (indicatorConstLp 2 (hq.meas ha) (measure_ne_top _ _) a)
        (indicatorConstLp 2 (hq.meas hb) (measure_ne_top _ _) b)) :
    Equation14 U V S := by
  intro x y
  refine cylinder_induction hq (fun z => Corr U V S z y) ?_ ?_ (corr_left _ _ _ y) x
  · intro j B b
    refine cylinder_induction hq (Corr U V S _) ?_ ?_ (corr_right _ _ _ _) y
    · exact fun k A a => h _ _ ⟨j,B,rfl⟩ ⟨k,A,rfl⟩ b a
    · intro f g hf hg
      unfold Corr at *
      simp only [map_add,average_add,inner_add_right]
      exact hf.add hg
  · intro f g hf hg
    unfold Corr at *
    simp only [inner_add_left]
    exact hf.add hg

end Witness
