module

public import PCoeff.RowIndex

/-! # The actual interval map agrees after ranking the top row -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}


theorem iet_label (σ : Equiv.Perm (Fin k))
    (ht : p.top = q.top.map σ) (hb : p.bottom = q.bottom.map σ) (x : Fin k → ℝ) :
    p.iet x = q.iet (x ∘ σ) := by
  funext t
  unfold Rows.iet
  rw [← Equiv.sum_comp σ]
  simp only [piece,ht,hb,index_position,Function.comp_apply]

theorem label (hp : p.Valid) :
    ∃ σ π : Equiv.Perm (Fin k), ∀ x, p.iet x = exchange π (x ∘ σ) := by
  obtain ⟨σ,hσ⟩ := enumerate hp.1 fun i ↦ (hp.2.2 i).1
  obtain ⟨τ,hτ⟩ := enumerate hp.2.1 fun i ↦ (hp.2.2 i).2
  let π := σ.trans τ.symm
  have hb : p.bottom = (initial π).bottom.map σ := by
    rw [← hτ,initial,List.map_map]
    congr 1
    funext i
    simp [π]
  exact ⟨σ,π,fun x ↦ (iet_label σ hσ.symm hb x).trans (initial_iet π _)⟩

theorem label_norm {x : Fin k → ℝ} (hx : Normalized x) (σ : Equiv.Perm (Fin k)) :
    Normalized (x ∘ σ) :=
  ⟨fun i ↦ hx.1 (σ i), (Equiv.sum_comp σ x).trans hx.2⟩

theorem label_dist (σ : Equiv.Perm (Fin k)) :
    Isometry (fun x : Fin k → ℝ ↦ x ∘ σ) := by
  apply Isometry.of_dist_eq
  intro x y
  refine le_antisymm ((dist_pi_le_iff dist_nonneg).mpr fun i ↦ dist_le_pi_dist _ _ (σ i)) ?_
  refine (dist_pi_le_iff dist_nonneg).mpr (fun i ↦ ?_)
  obtain ⟨j,rfl⟩ := σ.surjective i
  exact dist_le_pi_dist (x ∘ σ) (y ∘ σ) j

end Order

end PMix.Fixed
