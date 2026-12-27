module
public import Revision.Mean
public import Revision.Speeds

/-! Cyclic grids and averaging identities. -/
@[expose] public section
noncomputable section
namespace Katznelson.Sampler
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory


theorem grid_shift {p : ℕ} (hp : 0 < p) (f : Torus → ℝ) (b : ℕ) :
    mean (fun i : Fin p => f (b • root p + grid i)) = mean (fun i : Fin p => f (grid i)) := by
  let g (j : ℕ) := (1/(p:ℝ))*f (j • root p)
  have h (j : ℕ) : g (p+j) = g j := by simp [g,add_smul,root_order hp]
  have ht := Finset.sum_range_add g p b
  have hs := Finset.sum_range_add g b p
  simp only [h] at ht
  rw [add_comm b p,ht,add_comm _ (∑ i ∈ Finset.range b, g i)] at hs
  have he := (add_left_cancel hs).symm
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range] at he
  simpa only [mean,g,grid,add_smul] using he

theorem grid_multiple {p B : ℕ} (hp : 0 < p) (hB : 0 < B) (hd : B ∣ p)
    {t : Torus} (ht : ∃ j : ℕ, t = j • root B) : ∃ k : ℕ, t = k • root p := by
  obtain ⟨k,rfl⟩ := hd
  obtain ⟨j,rfl⟩ := ht
  exact ⟨j*k,by rw [mul_smul,root_link hB (Nat.pos_of_mul_pos_left hp)]⟩

end Katznelson.Sampler
end
