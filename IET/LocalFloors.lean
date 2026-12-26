module

public import IET.LocalMapTower
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The finite geometric partition at one future depth

The input is just a partition by tower levels, their labels and successive
translations. The result is the vector partition to which the adjoint
calculation applies.
-/

@[expose] public section
noncomputable section

namespace IET.Local

open Filter MeasureTheory Set IET.OneLetter ContinuousLinearMap
open scoped InnerProductSpace Topology

variable {H ι : Type*} {step : ι → H → H → Prop} {next : H → H}

theorem reads_of_steps {w : List ι} {s : H}
    (h : ∀ l : Fin w.length, step (w.get l) (next^[l.val] s) (next (next^[l.val] s))) :
    Reads step next w s := by
  induction w generalizing s with
  | nil => trivial
  | cons a w ih =>
    exact ⟨h ⟨0, by simp⟩, ih (s := next s) (fun l => h l.succ)⟩

variable [DecidableEq ι]

theorem marked_eq_sum [NormedAddCommGroup H] (next : H → H) (w : List ι) (s : H) (i : ι) :
    marked next w s i = ∑ l : Fin w.length, if w.get l = i then next^[l.val] s else 0 := by
  induction w generalizing s with
  | nil => simp [marked]
  | cons a w ih =>
    change _ = ∑ l : Fin (w.length + 1), if (a::w).get l = i then next^[l.val] s else 0
    rw [marked, ih, Fin.sum_univ_succ]
    rfl

variable {Y : Type*} [MeasurableSpace Y] {ω : Measure Y} {S : Y → Y}
  {B : ι → Set Y} {w : ι → List ι} [Fintype ι]

/-- Geometric tower partition, with arbitrary values for the unused
levels past the end of each word. -/
structure Floors (ω : Measure Y) (S : Y → Y) (B : ι → Set Y) (w : ι → List ι) where
  level : ι → ℕ → Set Y
  meas : ∀ j l, MeasurableSet (level j l)
  move : ∀ j l, l+1 < (w j).length → S ⁻¹' level j (l+1) =ᵐ[ω] level j l
  label : ∀ j (l : Fin (w j).length), level j l.val ≤ᵐ[ω] B ((w j).get l)
  partition : ∀ᵐ y ∂ω, ∃! d : Σ j, Fin (w j).length, y ∈ level d.1 d.2.val
  distinct : ∀ᵐ y ∂ω, ∀ i j, y ∈ B i → y ∈ B j → i = j

variable [IsFiniteMeasure ω]

def forward (hS : MeasurePreserving S ω ω) : Lp ℂ 2 ω → Lp ℂ 2 ω :=
  adjoint (pull hS).toContinuousLinearMap

omit [IsFiniteMeasure ω] in
theorem forward_pull (hS : MeasurePreserving S ω ω) (s : Lp ℂ 2 ω) :
    forward hS (pull hS s) = s :=
  congrArg (fun A : Lp ℂ 2 ω →L[ℂ] Lp ℂ 2 ω => A s) (pull hS).adjoint_comp_self

omit [IsFiniteMeasure ω] in
theorem pull_forward (hS : MeasurePreserving S ω ω) (hs : Function.Surjective (pull hS))
    (s : Lp ℂ 2 ω) : pull hS (forward hS s) = s := by
  obtain ⟨r, rfl⟩ := hs s
  rw [forward_pull]

namespace Floors

omit [Fintype ι] [DecidableEq ι] in
theorem level_eq (F : Floors ω S B w) (hS : MeasurePreserving S ω ω) (j : ι)
    (l : ℕ) (hl : l < (w j).length) :
    (forward hS)^[l] (flag ω (F.meas j 0)) = flag ω (F.meas j l) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have he : pull hS (flag ω (F.meas j (l+1))) = flag ω (F.meas j l) := by
      apply Lp.ext
      have ht := (Lp.coeFn_compMeasurePreserving (flag ω (F.meas j (l+1))) hS).trans
        (hS.quasiMeasurePreserving.ae_eq_comp (flag_ae (μ := ω) (F.meas j (l+1))))
      filter_upwards [ht, F.move j l hl, flag_ae (μ := ω) (F.meas j l)] with y h₁ h₂ h₃
      change (S y ∈ F.level j (l+1)) = (y ∈ F.level j l) at h₂
      change (pull hS (flag ω (F.meas j (l+1)))) y = _ at h₁
      rw [h₁, h₃]
      by_cases h : y ∈ F.level j l <;> simp [h₂, h]
    rw [Function.iterate_succ_apply', ih (by omega), ← he, forward_pull]

omit [Fintype ι] [DecidableEq ι] in
theorem reads (F : Floors ω S B w) (hS : MeasurePreserving S ω ω)
    (hs : Function.Surjective (pull hS)) (hB : ∀ i, MeasurableSet (B i)) (j : ι) :
    Reads (Branch hS hB) (forward hS) (w j) (flag ω (F.meas j 0)) := by
  apply reads_of_steps
  intro l
  rw [F.level_eq hS j l.val l.isLt]
  refine ⟨cut_fix _ ?_, pull_forward hS hs _⟩
  filter_upwards [F.label j l, flag_ae (μ := ω) (F.meas j l.val)] with y hy hflag hn
  rw [hflag, indicator_of_notMem (mt hy hn)]

/-- The marked indicators at every occurrence of a given letter sum
to its full indicator in the normalized L² space. -/
theorem marked_partition (F : Floors ω S B w) (hS : MeasurePreserving S ω ω)
    (hB : ∀ i, MeasurableSet (B i)) (i : ι) :
    flag ω (hB i) = ∑ j, marked (forward hS) (w j) (flag ω (F.meas j 0)) i := by
  classical
  let D := Σ j, Fin (w j).length
  let V (d : D) := if (w d.1).get d.2 = i then flag ω (F.meas d.1 d.2.val) else 0
  have he : (∑ j, marked (forward hS) (w j) (flag ω (F.meas j 0)) i) =
      ∑ d : D, V d := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro j _
    rw [marked_eq_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [F.level_eq hS j l.val l.isLt]
  rw [he]
  have hv (d : D) : ∀ᵐ y ∂ω, V d y =
      if (w d.1).get d.2 = i ∧ y ∈ F.level d.1 d.2.val then 1 else 0 := by
    filter_upwards [flag_ae (μ := ω) (F.meas d.1 d.2.val), Lp.coeFn_zero ℂ 2 ω]
      with y h₁ h₂
    unfold V
    split
    · rename_i h
      rw [h₁]
      by_cases h' : y ∈ F.level d.1 d.2.val
      · rw [ite_eq_left ⟨h,h'⟩, indicator_of_mem h']
      · rw [ite_eq_right (fun hh => h' hh.2), indicator_of_notMem h']
    · rename_i h
      rw [h₂]
      rw [ite_eq_right (fun hh => h hh.1)]
      rfl
  apply Lp.ext
  filter_upwards [F.partition, F.distinct, flag_ae (μ := ω) (hB i), ae_all_iff.mpr hv,
    ae_all_iff.mpr (fun d : D => F.label d.1 d.2), Lp.coeFn_finsetSum Finset.univ V]
    with y hy hd h₁ h₂ h₃ h₄
  obtain ⟨d, hmem, huniq⟩ := hy
  rw [h₁, h₄, Finset.sum_apply, Finset.sum_eq_single d]
  · rw [h₂]
    have hiff : (w d.1).get d.2 = i ↔ y ∈ B i :=
      ⟨fun h => h ▸ h₃ d hmem, fun h => hd _ _ (h₃ d hmem) h⟩
    by_cases h : y ∈ B i
    · rw [ite_eq_left ⟨hiff.mpr h, hmem⟩, indicator_of_mem h]
    · rw [ite_eq_right (fun hh => h (hiff.mp hh.1)), indicator_of_notMem h]
  · intro d' _ hne
    have hnot : y ∉ F.level d'.1 d'.2.val := fun h => hne (huniq d' h)
    simp [h₂ d', hnot]
  · simp

end Floors

end IET.Local

end
