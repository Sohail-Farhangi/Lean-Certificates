module

public import PCoeff.LineageActual
public import PMix.ProbeCompare
public import PMix.ProbeSource
public import PMix.ProbeFloor
public import PMix.ProbeOrigin

/-! # Comparing the displacements of continuity tests -/
@[expose] public section
noncomputable section

section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Lineage
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {R₀ : Docket n} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

theorem compare_clash {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {m : Measure Y} [IsFiniteMeasure ν] [IsFiniteMeasure m]
    {a b : X → Y} (ha : MeasurePreserving a ν m) (hb : MeasurePreserving b ν m)
    {E F : Set Y} (he : MeasurableSet E) (hf : MeasurableSet F) :
    ν.real {x | ¬ (a x ∈ E ↔ b x ∈ E)} ≤
      ν.real {x | ¬ (a x ∈ F ↔ b x ∈ F)} + 2*(m.real (E \ F) + m.real (F \ E)) := by
  let D := (E \ F) ∪ (F \ E)
  have hd : MeasurableSet D := (he.diff hf).union (hf.diff he)
  have hs : {x | ¬ (a x ∈ E ↔ b x ∈ E)} ⊆
      {x | ¬ (a x ∈ F ↔ b x ∈ F)} ∪ (a ⁻¹' D ∪ b ⁻¹' D) := by
    intro x
    simp only [D,mem_union,mem_preimage,Set.mem_sdiff,mem_ofPred_eq]
    tauto
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_union_le _ _).trans ?_)))
  rw [ha.measureReal_preimage hd.nullMeasurableSet,hb.measureReal_preimage hd.nullMeasurableSet,
    ← two_mul]
  exact mul_le_mul_of_nonneg_left (measureReal_union_le _ _) (by norm_num)

end PMix.Lineage
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}



open PMix.Cuts PMix.Zip PMix.Variation

theorem hits_source {z : Plane} {S : Set (Fin (n+2) × ℝ)}
    (hz : z.1 ∈ piece R₀.row.top
      (total (height A h ω p) • (P.level p).width) I)
    (hy : z.2 ∈ Set.Ico 0 (unitHeight (height A h ω p) I)) :
    (source R₀ x (total (height A h ω p)) z).1 ∈ P.hits p S ↔
    (I,(total (height A h ω p))⁻¹*(⌊total (height A h ω p)*z.2⌋₊:ℝ)) ∈ S := by
  let a := total (height A h ω p)
  have ha : 0 < a := (P.regular.at_height p).pos
  have hu : a⁻¹*z.1 ∈ piece R₀.row.top (P.level p).width I := by
    rw [← piece_smul ha,mul_inv_cancel_left₀ ha.ne']
    exact hz
  have hv : a*z.2 ∈ Set.Ico 0 (height A h ω p I) :=
    ⟨mul_nonneg ha.le hy.1,(lt_inv_mul_iff₀ ha).mp hy.2⟩
  exact P.hits_at ((P.level p).floor_short hv)
    ((P.level p).flattened (p:=(a⁻¹*z.1,a*z.2)) P.norm hu hv).1

end PMix.Lineage.Chain
end

section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Lineage
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {R₀ : Docket n} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

theorem lower_tendsto {s y : ℕ → ℝ} {a : ℝ} (hs : Tendsto s atTop atTop)
    (hy : Tendsto y atTop (𝓝 a)) (ha : 0 < a) :
    Tendsto (fun j ↦ (s j)⁻¹*(⌊s j*y j⌋₊:ℝ)) atTop (𝓝 a) := by
  have hl := hy.sub hs.inv_tendsto_atTop
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hy ?_ ?_
  · filter_upwards [hs.eventually (eventually_gt_atTop 0)] with j hj
    rw [le_inv_mul_iff₀ hj,mul_sub,Pi.inv_apply,mul_inv_cancel₀ hj.ne']
    linarith only [Nat.lt_floor_add_one (s j*y j)]
  filter_upwards [hs.eventually (eventually_gt_atTop 0),hy.eventually (Ici_mem_nhds ha)]
    with j hj h
  rw [inv_mul_le_iff₀ hj]
  exact Nat.floor_le (mul_nonneg hj.le h)

theorem fixed_event {Y : Type*} [TopologicalSpace Y] {s : Set Y} {a : Y} {f : ℕ → Y}
    (ha : a ∉ frontier s) (hf : Tendsto f atTop (𝓝 a)) :
    ∀ᶠ j in atTop, f j ∈ s ↔ a ∈ s := by
  by_cases h : a ∈ closure s
  · have hi : a ∈ interior s := by_contra fun he ↦ ha ⟨h,he⟩
    filter_upwards [hf.eventually (mem_interior_iff_mem_nhds.mp hi)] with j hj
    exact iff_of_true hj (interior_subset hi)
  filter_upwards [hf.eventually (isClosed_closure.isOpen_compl.mem_nhds h)] with j hj
  exact iff_of_false (fun he ↦ hj (subset_closure he)) (fun he ↦ h (subset_closure he))

end PMix.Lineage
end

section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Lineage
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {R₀ : Docket n} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

theorem short_window {v : ℕ → ℕ → ℝ} {s : ℕ → ℝ} {ε : ℝ} (he : 0 < ε)
    (hs : ∀ j, 0 < s j)
    (h : ∀ m k : ℕ → ℕ, Tendsto m atTop atTop →
      Tendsto (fun j ↦ (s (m j))⁻¹*(k j:ℝ)) atTop (𝓝 0) →
      Tendsto (fun j ↦ v (m j) (k j)) atTop (𝓝 0)) :
    ∃ F > 0, ∀ᶠ j in atTop, ∀ i < ⌈F*s j⌉₊, v j i ≤ ε := by
  by_contra hn
  let a : ℕ → ℝ := fun j ↦ 1/((j:ℝ)+1)
  have h₁ (j : ℕ) : ∃ m ≥ j, ∃ k : ℕ, k < ⌈a j*s m⌉₊ ∧ ε < v m k := by
    have ho : 0 < a j := by unfold a; positivity
    have ht : ¬ (∀ᶠ m in atTop, ∀ i < ⌈a j*s m⌉₊, v m i ≤ ε) := fun e ↦ hn ⟨_,ho,e⟩
    obtain ⟨m,hm,hj⟩ := ((not_eventually.mp ht).and_eventually (eventually_ge_atTop j)).exists
    exact ⟨m,hj,by simpa only [not_forall,exists_prop,not_le] using hm⟩
  choose m hm k hk hv using h₁
  have htop : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  have hl : Tendsto (fun j ↦ (s (m j))⁻¹*(k j:ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto a atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun j ↦ mul_nonneg (inv_pos.mpr (hs _)).le (Nat.cast_nonneg _)) ?_
    intro j
    rw [inv_mul_le_iff₀ (hs _),mul_comm]
    exact (Nat.lt_ceil.mp (hk j)).le
  obtain ⟨j,hj⟩ := ((h m k htop hl).eventually (Iio_mem_nhds he)).exists
  exact (hv j).not_ge (le_of_lt hj)

end PMix.Lineage
end
