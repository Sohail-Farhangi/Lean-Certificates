module

public import PMix.FlagDrift

/-! # The compact space of a directed line and a transverse direction -/
@[expose] public section
noncomputable section
open Matrix Set
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {δ : ℝ} {x y : Row k}

def flags (k : ℕ) (δ : ℝ) : Set (Row k × Row k) :=
  {z | Placed δ z.1 z.2 ∧ total z.2 = 0}

abbrev Flag (k : ℕ) (δ : ℝ) := ↥(flags k δ)

theorem total_cont (k : ℕ) : Continuous (total (k := k)) := by
  unfold total
  fun_prop

theorem cross_cont (k : ℕ) : Continuous (fun z : Row k × Row k ↦ cross z.1 z.2) := by
  unfold cross
  fun_prop

theorem flags_closed (k : ℕ) (δ : ℝ) : IsClosed (flags k δ) := by
  let X := Row k × Row k
  have he : flags k δ =
      (⋂ i, {z : X | 0 ≤ z.1 i}) ∩ {z : X | total z.1 = 1} ∩
      (⋂ i, {z : X | δ * total z.1 ≤ z.1 i}) ∩
      {z : X | ‖cross z.1 z.2‖ = 1} ∩ {z : X | total z.2 = 0} := by
    ext z
    simp only [flags,Set.mem_ofPred,mem_inter_iff,mem_iInter]
    exact ⟨fun ⟨⟨a,b,c,d⟩,e⟩ ↦ ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,
      fun ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ ↦ ⟨⟨a,b,c,d⟩,e⟩⟩
  rw [he]
  exact ((((isClosed_iInter fun i ↦ isClosed_le continuous_const
      ((continuous_apply i).comp continuous_fst)).inter
      (isClosed_eq ((total_cont _).comp continuous_fst) continuous_const)).inter
      (isClosed_iInter fun i ↦ isClosed_le
        (continuous_const.mul ((total_cont _).comp continuous_fst))
        ((continuous_apply i).comp continuous_fst))).inter
      (isClosed_eq (cross_cont _).norm continuous_const)).inter
    (isClosed_eq ((total_cont _).comp continuous_snd) continuous_const)

theorem flags_compact (k : ℕ) (δ : ℝ) : IsCompact (flags k δ) := by
  refine (isCompact_closedBall (0 : Row k × Row k) ((k:ℝ)+1)).of_isClosed_subset
    (flags_closed _ _) ?_
  rintro ⟨x,y⟩ ⟨h,hy⟩
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
  apply max_le
  · exact ((norm_total h.nonneg).trans_eq h.total_one).trans (le_add_of_nonneg_left (by positivity))
  · have hb := bound_center (zero_lt_one.trans_eq h.total_one.symm) y
    rw [center,hy,zero_div,zero_smul,sub_zero,h.unit,h.total_one,mul_one,div_one] at hb
    exact hb.trans (le_add_of_nonneg_right zero_le_one)

instance (k : ℕ) (δ : ℝ) : CompactSpace (Flag k δ) :=
  isCompact_iff_compactSpace.mp (flags_compact k δ)

end PMix.Wedge
