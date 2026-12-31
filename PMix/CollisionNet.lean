module

public import PMix.CollisionSplit

/-! # A fixed finite mesh for both heights -/
@[expose] public section
noncomputable section
namespace PMix.Isolation
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory
variable {X : Type*} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m] {f : X → ℝ}

open PMix.Variation

structure Net (a : ℝ) where
  pts : Finset Plane
  cover : ∀ x y : ℝ, x ∈ Icc (0:ℝ) 1 → y ∈ Icc (0:ℝ) 1 →
    ∃ p ∈ pts, dist (x,y) p < a

theorem mesh {a : ℝ} (ha : 0 < a) : Nonempty (Net a) := by
  have hc : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover (fun p : Plane ↦ Metric.ball p a)
    (fun _ ↦ Metric.isOpen_ball) (fun p _ ↦ mem_iUnion.mpr ⟨p,Metric.mem_ball_self ha⟩)
  refine ⟨s,fun x y hx hy ↦ ?_⟩
  obtain ⟨p,hp,hd⟩ := mem_iUnion₂.mp (hs (show (x,y) ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
    from ⟨hx,hy⟩))
  exact ⟨p,hp,hd⟩

namespace Net
variable {a : ℝ} (M : Net a)

abbrev Index (n : ℕ) := (Fin (n+1) × Fin (n+1)) × M.pts

instance (n : ℕ) : Nonempty (M.Index n) := by
  obtain ⟨p,hp,-⟩ := M.cover 0 0 ⟨le_rfl,zero_le_one⟩ ⟨le_rfl,zero_le_one⟩
  exact ⟨(0,0),p,hp⟩

def quota (n : ℕ) := (1:ℝ)/2 / Fintype.card (M.Index n)

theorem pos (n : ℕ) : 0 < M.quota n := by
  have hn : 0 < Fintype.card (M.Index n) := Fintype.card_pos
  unfold quota
  positivity

theorem cost (n : ℕ) : Fintype.card (M.Index n) * M.quota n = 1/2 := by
  have hn : 0 < Fintype.card (M.Index n) := Fintype.card_pos
  rw [quota,mul_div_cancel₀ _ (by positivity)]

end Net
end PMix.Isolation
