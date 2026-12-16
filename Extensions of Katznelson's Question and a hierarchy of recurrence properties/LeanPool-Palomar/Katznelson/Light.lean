module
public import Katznelson.Phase

/-! Simultaneous bounded lookup on any finite collection of axes. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset
variable {ι : Type} [Fintype ι] [Nonempty ι] {P : ℕ} {ρ : ℝ}

def light (P : ℕ) (f : ι → ℝ) (v : ι → Label) : ℝ :=
  univ.inf' univ_nonempty (fun i => mask P (f i) (v i))

theorem light_some (P : ℕ) (f : ι → ℝ) : Peaked (light P f) := by
  let i := Classical.arbitrary ι
  have h (v : ι → Label) : light P f v ≤ 1 :=
    (inf'_le _ (mem_univ i)).trans (((mask_peak _ _).1 _).2)
  refine ⟨fun v => ⟨le_inf' _ _ (fun j _ => ((mask_peak _ _).1 _).1),h v⟩,?_⟩
  choose v hv using fun i => (mask_peak P (f i)).2
  exact ⟨v,le_antisymm (h v) (le_inf' _ _ (fun j _ => (hv _).ge))⟩

theorem light_pos {f : ι → ℝ} {v : ι → Label} (h : 0 < light P f v) (i : ι) :
    0 < mask P (f i) (v i) := (lt_inf'_iff _).mp h _ (mem_univ _)

theorem light_change {f g : ι → ℝ} (v : ι → Label)
    (h : ∀ i, |mask P (g i) (v i) - mask P (f i) (v i)| ≤ ρ) :
    |light P g v - light P f v| ≤ ρ := by
  obtain ⟨i,hi,he⟩ := exists_mem_eq_inf' univ_nonempty (fun i => mask P (f i) (v i))
  obtain ⟨j,hj,hj'⟩ := exists_mem_eq_inf' univ_nonempty (fun j => mask P (g j) (v j))
  rw [abs_le,light,light,hj',he]
  have hu := inf'_le (fun i => mask P (f i) (v i)) hj
  have hv := inf'_le (fun j => mask P (g j) (v j)) hi
  rw [he] at hu
  rw [hj'] at hv
  constructor <;> linarith [(abs_le.mp (h i)).2,(abs_le.mp (h j)).1]

def ticks (P : ℕ) (f : ι → ℝ) (v : ι → Label) (i : ι) :=
  pick P (f i) (v i)

theorem tick_change (S : Scale ρ) {f g : ι → ℝ} {e : ι → ℤ} {v : ι → Label}
    (he : ∀ i, |e i| ≤ 1) (h : ∀ i, Tracks S.P S.ν (f i) (g i) (e i))
    (hf : 0 < light S.P f v) (hg : 0 < light S.P g v) (i : ι) :
    ticks S.P g v i = ticks S.P f v i + e i :=
  S.adjust (he i) (h i) (light_pos hf i) (light_pos hg i)

end Katznelson.FiniteRotation
end
