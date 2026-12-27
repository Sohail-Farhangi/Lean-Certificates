module
public import Revision.Loop
public import Katznelson.Tempo

/-! From a translated grid to a slow periodic multiplier and to test integrals. -/
@[expose] public section
noncomputable section
namespace Katznelson.CompactGrid
open Finset
open MeasureTheory
open scoped ENNReal
variable {G : Type} [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
open Tower (phase phase_near phase_grid)
open FiniteRotation
variable {m N : ℕ} {δ α ε B : ℝ}


omit [Group G] [IsTopologicalGroup G] in
theorem slice_bound (μ : Measure G) [IsFiniteMeasure μ] (x : G) (v : ℝ)
    (F : G → ℝ) (hf : Continuous F) (hv : |v| ≤ B) (hb : ∀ y, |F y| ≤ B)
    (he : 0 ≤ ε) (hg : ∀ y, dist x y < δ → |v - F y| ≤ ε) :
    |μ.real Set.univ*v - ∫ y, F y ∂μ| ≤
      μ.real Set.univ*ε + μ.real {y | δ ≤ dist x y}*(2*B) := by
  let S := {y | δ ≤ dist x y}
  have hs : MeasurableSet S := (isClosed_le continuous_const
    (continuous_const.dist continuous_id)).measurableSet
  have hi : Integrable F μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl : ∀ y, |v-F y| ≤ ε + S.indicator (fun _ => 2*B) y := by
    intro y
    by_cases h : y ∈ S
    · rw [Set.indicator_of_mem h]
      linarith [abs_sub v (F y),hb y]
    rw [Set.indicator_of_notMem h,add_zero]
    exact hg y (not_le.mp h)
  have ht := abs_integral_le_integral_abs.trans
    (integral_mono (((integrable_const v).sub hi).abs)
      ((integrable_const ε).add ((integrable_const (2*B)).indicator hs)) hl)
  change |∫ y, v - F y ∂μ| ≤ ∫ y, ε + S.indicator (fun _ => 2*B) y ∂μ at ht
  simp only [integral_sub (integrable_const _) hi,integral_add (integrable_const _)
    ((integrable_const _).indicator hs),integral_const,integral_indicator_const _ hs,
    smul_eq_mul] at ht
  exact ht

def mean (v : Fin m → ℝ) := ∑ l, (1/(m:ℝ))*v l

theorem coupled_bound (hm : 0 < m) {f : Fin m → G}
    (hc : Coupled (law (G:=G)) f δ α)
    (v : Fin m → ℝ) (F : G → ℝ) (hf : Continuous F)
    (hv : ∀ l, |v l| ≤ B) (hb : ∀ y, |F y| ≤ B) (he : 0 ≤ ε)
    (hg : ∀ l y, dist (f l) y < δ → |v l - F y| ≤ ε) :
    |mean v - ∫ y, F y ∂(law (G:=G))| ≤ ε + α*(2*B) := by
  obtain ⟨K,hK,hmass,hsum,hbad⟩ := hc
  have hB := (abs_nonneg _).trans (hb 1)
  have hi (l : Fin m) : Integrable F (K l) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [mean,← hsum,integral_finsetSum_measure (fun l _ => hi l),← sum_sub_distrib]
  have ht (l : Fin m) := slice_bound (K l) _ _ F hf (hv l) hb he (hg l)
  simp_rw [hmass] at ht
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun i _ => ht i)).trans
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_assoc,mul_one_div,div_self (by positivity),one_mul,← sum_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hbad.le (by positivity))

structure Tempo (N : ℕ) (δ α : ℝ) where
  m : ℕ
  long : 2 ≤ m
  h : ℤ → G
  per : Function.Periodic h ((m*N:ℕ):ℤ)
  slow : ∀ x t : ℤ, |(t:ℝ)| ≤ N → dist (h (x+t)) (h x) < δ
  sample : ∀ x : ℤ, Coupled (law (G:=G))
    (fun l : Fin m => h (x+(l.val:ℤ)*N)) δ α

theorem tempo [PathConnectedSpace G] (hN : 0 < N) (hδ : 0 < δ) (ha : 0 < α) : Nonempty (Tempo (G:=G) N δ α) := by
  obtain ⟨m,r,hm,_,hs,hc⟩ := spacer (G:=G) hδ ha
  refine ⟨⟨m,hm,r ∘ phase m N,?_,?_,?_⟩⟩
  · intro x
    simp only [Function.comp_apply,phase,add_smul,natCast_zsmul,
      root_order (by positivity : 0 < m*N),add_zero]
  · intro x t ht
    simp only [Function.comp_apply,phase,add_smul]
    exact hs _ _ (phase_near (by omega) hN ht)
  intro x
  simp only [Function.comp_apply,phase_grid (by omega : 0 < m) hN]
  exact hc _

end Katznelson.CompactGrid
end
