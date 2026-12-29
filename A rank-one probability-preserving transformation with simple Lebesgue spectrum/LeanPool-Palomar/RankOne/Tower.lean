module

public import RankOne.Limit

/-!
# Obtain genuine disjoint towers

Intersect the full-measure sets where the cutting rules hold at all
times. This set is invariant. Restrict the marked bases to it, so that
the level equations hold as identities of sets. Compute their widths
and bound the measure of the remainder.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Recipe

variable (R : Recipe)

/-- Remove one invariant null set, so all tower identities hold literally. -/
def valid : Set X :=
  {x | ∀ (k : ℤ) (s : ℕ), shift k x ∈ R.separated s ∧ shift k x ∈ R.copied s}

lemma valid_meas : MeasurableSet R.valid := by
  have e : R.valid = ⋂ k : ℤ, ⋂ s : ℕ, shift k ⁻¹' (R.separated s ∩ R.copied s) := by
    ext x
    simp [valid]
  rw [e]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun s ↦
    (((R.separated_clopen s).inter (R.copied_clopen s)).preimage
      (shift_cont k)).isOpen.measurableSet

lemma valid_shift (k : ℤ) (x : X) : shift k x ∈ R.valid ↔ x ∈ R.valid := by
  have h (l : ℤ) (y : X) (hy : y ∈ R.valid) : shift l y ∈ R.valid := by
    intro m s
    rw [← shift_add]
    exact hy (m+l) s
  exact ⟨fun hx ↦ by simpa using h (-k) (shift k x) hx, h k x⟩

def level (s : ℕ) (i : ℤ) : Set X := mark s i ∩ R.valid

abbrev floorSet (s : ℕ) (i : Fin (R.h s)) := R.level s i.val

def tower (s : ℕ) := ⋃ i, R.floorSet s i

lemma level_meas (s : ℕ) (i : ℤ) : MeasurableSet (R.level s i) :=
  (mark_meas _ _).inter R.valid_meas

lemma tower_meas (s : ℕ) : MeasurableSet (R.tower s) :=
  MeasurableSet.iUnion fun _ ↦ R.level_meas _ _

lemma level_shift (s : ℕ) (i k : ℤ) (x : X) :
    shift k x ∈ R.level s i ↔ x ∈ R.level s (i-k) := by
  simp only [level,mem_inter_iff,mark_shift,valid_shift]

lemma level_back (s : ℕ) (i : ℤ) : shift (-i) ⁻¹' R.level s 0 = R.level s i := by
  ext x
  simp [level_shift]

lemma level_iter (s i : ℕ) : move^[i] '' R.level s 0 = R.level s i := by
  rw [move_iter]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [level_shift,sub_self]
  · intro hx
    exact ⟨shift (-(i:ℤ)) x,by simpa only [level_shift,sub_neg_eq_add,zero_add] using hx,shift_right _ _⟩

lemma level_unique {s : ℕ} {x : X} {i j : Fin (R.h s)}
    (hi : x ∈ R.floorSet s i) (hj : x ∈ R.floorSet s j) : i = j := by
  have h : x ∈ R.separated s := by simpa using (hi.2 0 s).1
  exact h i j hi.1 hj.1

lemma floors_disjoint (s : ℕ) : Pairwise (Function.onFun Disjoint (R.floorSet s)) :=
  fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hi hj ↦ hij (R.level_unique hi hj)

lemma level_copies (s : ℕ) (i : ℤ) (x : X) :
    x ∈ R.level s i ↔ ∃ j, x ∈ R.level (s+1) (R.base s j + i) := by
  by_cases hx : x ∈ R.valid
  · have hc := (hx (-i) s).2
    change shift (-i) x ∈ mark s 0 ↔ ∃ j, shift (-i) x ∈ mark (s+1) (R.base s j) at hc
    simpa [level,hx,mark_shift] using hc
  · simp [level,hx]

lemma level_union (s : ℕ) :
    R.level s 0 = ⋃ j, R.level (s+1) (R.base s j) := by
  ext x
  simpa only [add_zero,mem_iUnion] using R.level_copies s 0 x

namespace Realization
variable {R : Recipe} (S : R.Realization)

lemma valid_ae : ∀ᵐ x ∂S.μ, x ∈ R.valid := by
  change ∀ᵐ x ∂S.μ, ∀ k s, _
  rw [ae_all_iff]
  intro k
  rw [ae_all_iff]
  intro s
  exact (S.pres k).quasiMeasurePreserving.ae ((S.unique s).and (S.copy s))

lemma mark_eq (s : ℕ) (i : ℤ) : R.level s i =ᵐ[S.μ] mark s i := by
  filter_upwards [S.valid_ae] with x hx
  simp [level,hx]

def width (s : ℕ) : ℝ := S.μ.real (R.level s 0)

lemma width_mark (s : ℕ) : S.width s = S.μ.real (mark s 0) := measureReal_congr (S.mark_eq _ _)

lemma width_next (s : ℕ) : S.width s = R.N s * S.width (s+1) := by
  rw [width_mark,width_mark]
  exact R.split_width S.pres (S.unique _) (S.copy _)

lemma width_pos (s : ℕ) : 0 < S.width s := by
  have hs : 0 < 1-rate (s+1) := by rw [rate_succ]; linarith [rate_le s]
  have h := hs.trans_le (S.large (s+1))
  rw [width_next,width_mark]
  exact mul_pos (by exact_mod_cast R.npos s) (pos_of_mul_pos_right h (by positivity))

lemma level_width (s : ℕ) (i : ℤ) : S.μ.real (R.level s i) = S.width s := by
  rw [← R.level_back]
  exact (S.pres _).measureReal_preimage (R.level_meas _ _).nullMeasurableSet

lemma size (s : ℕ) : S.μ.real (R.tower s) = R.h s * S.width s := by
  rw [tower,measureReal_iUnion_fintype (R.floors_disjoint _) (fun _ ↦ R.level_meas _ _)]
  simp [floorSet,S.level_width]

lemma uncovered (s : ℕ) : S.μ.real (R.tower s)ᶜ ≤ rate s := by
  rw [measureReal_compl (R.tower_meas _),probReal_univ,S.size,S.width_mark]
  linarith [S.large s]

end Realization
end Recipe
end RankOne
