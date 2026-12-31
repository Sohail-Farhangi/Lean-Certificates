module

public import PMix.RowCollapse
public import PCoeff.GroupingHit
public import PMix.Signed

/-! # Escape of a column into one of the strict sign cones -/
@[expose] public section
noncomputable section
open Matrix PMix.SectionMap Filter Topology
open scoped Matrix
namespace PMix.Wedge
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {δ : ℝ} {v : Row k}

theorem Wide.sign_escape (h : Wide A δ) (a : ι)
    (hr : ∀ x, (∀ i, 0 ≤ x i) → Spread (x ᵥ* A a) δ) (hv : v ≠ 0) :
    ∃ w : List ι, Signed (multiply A w *ᵥ v) := by
  have hk := h.dim
  have : NeZero k := ⟨by omega⟩
  obtain ⟨x,hx,φ,hφ⟩ := (h.adm a).row_limit h.pos hr
  obtain ⟨w,hw⟩ := h.row_hit hx hv
  let u := multiply A w *ᵥ v
  let t := x ⬝ᵥ u
  have ht : 0 < t*t := mul_self_pos.mpr (by
    unfold t u
    rw [Matrix.dotProduct_mulVec]
    exact hw)
  have hc : Continuous (fun y : Row k ↦ t * (y ⬝ᵥ u)) := by unfold dotProduct; fun_prop
  have he : ∀ᶠ n in atTop, ∀ i, 0 < t * (ray (A a^(φ n+1)) (axis i) ⬝ᵥ u) :=
    eventually_all.mpr fun i ↦ (hc.continuousAt.tendsto.comp (hφ _ (axis_simple i))).eventually
      (lt_mem_nhds ht)
  obtain ⟨n,hn⟩ := he.exists
  refine ⟨List.replicate (φ n+1) a ++ w, t, ?_⟩
  rw [multiply_append,← mulVec_mulVec]
  have hw' : multiply A (List.replicate (φ n + 1) a) = A a ^ (φ n+1) := by
    simp [multiply]
  rw [hw']
  intro i
  have hi := hn i
  rw [ray_eq,axis_row,smul_dotProduct,smul_eq_mul,mul_left_comm] at hi
  have hp := zero_lt_one.trans_le (((h.adm a).power (φ n+1)).grows i)
  exact pos_of_mul_pos_right hi (inv_pos.mpr hp).le


theorem Wide.sign_length (h : Wide A δ) (a : ι)
    (hr : ∀ x, (∀ i, 0 ≤ x i) → Spread (x ᵥ* A a) δ) :
    ∃ L : ℕ, 0 < L ∧ ∀ v : Row k, v ≠ 0 →
      ∃ w : List ι, w.length = L ∧ Signed (multiply A w *ᵥ v) := by
  by_contra! hn
  choose v hv he using fun n : ℕ ↦ hn (n+1) (Nat.succ_pos _)
  let x (n : ℕ) := ‖v n‖⁻¹ • v n
  have hx (n) : x n ∈ Metric.sphere (0 : Row k) 1 := by
    simp only [Metric.mem_sphere,dist_zero_right,x,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv n))]
  obtain ⟨y,hy,φ,hφ,ht⟩ := (isCompact_sphere (0 : Row k) 1).tendsto_subseq hx
  have hy' : y ≠ 0 := by rintro rfl; simp at hy
  obtain ⟨w,hw⟩ := h.sign_escape a hr hy'
  have hc : Continuous (fun z : Row k ↦ multiply A w *ᵥ z) := by
    apply continuous_pi
    intro i
    unfold Matrix.mulVec dotProduct
    fun_prop
  obtain ⟨n,hs,hl⟩ := ((hw.eventual (hc.continuousAt.tendsto.comp ht)).and
    (hφ.tendsto_atTop.eventually (eventually_ge_atTop w.length))).exists
  change Signed (multiply A w *ᵥ (‖v (φ n)‖⁻¹ • v (φ n))) at hs
  rw [mulVec_smul] at hs
  let u := List.replicate (φ n + 1 - w.length) a
  apply he (φ n) (u ++ w) (by unfold u; rw [List.length_append,List.length_replicate]; omega)
  rw [multiply_append,← mulVec_mulVec]
  exact hs.unscale.mul (Admissible.words h.adm u)

end PMix.Wedge
