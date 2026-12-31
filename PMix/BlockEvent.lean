module

public import PMix.FloorLaw
public import PMix.WideCap
public import PMix.SameFloor

/-! # Consecutive blocks of levels and their names -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



def blockSet (p : ℕ) (I : Fin (n+2)) (l : ℕ) : Set ℝ :=
    ⋃ a ∈ range l, (P.level p).floorSet I a

variable {l : ℕ}

theorem block_meas (hl : l ≤ P.clock p I) : MeasurableSet (P.blockSet p I l) :=
  Finset.measurableSet_biUnion _ fun _ ha ↦ (P.level p).floor_meas ((mem_range.mp ha).trans_le hl)

theorem block_disjoint (hl : l ≤ P.clock p I) :
    ∀ a ∈ range l, ∀ b ∈ range l, a ≠ b →
      Disjoint ((P.level p).floorSet I a) ((P.level p).floorSet I b) := by
  intro a ha b hb hn
  exact (P.level p).path.level_disjoint (even_valid _) (P.level p).cut
    ((mem_range.mp ha).trans_le hl) ((mem_range.mp hb).trans_le hl)
    (fun he ↦ hn (Prod.mk.inj he).2)

theorem block_mass (hl : l ≤ P.clock p I) :
    μ.real (P.blockSet p I l) = l * (P.level p).width I := by
  unfold blockSet
  rw [measureReal_biUnion_finset (fun i hi j hj ↦ P.block_disjoint hl i hi j hj)
    (fun _ ha ↦ (P.level p).floor_meas ((mem_range.mp ha).trans_le hl))]
  exact (sum_congr rfl fun _ ha ↦ (P.level p).mass P.norm
    ((mem_range.mp ha).trans_le hl)).trans (by simp)

theorem block_event (hl : l ≤ P.clock p I) :
    event (P.blockSet p I l) = ∑ a ∈ range l, event ((P.level p).floorSet I a) :=
  event_sum _ _ (fun _ ha ↦ (P.level p).floor_meas ((mem_range.mp ha).trans_le hl))
    (P.block_disjoint hl)

end PMix.Reversal.Chain
