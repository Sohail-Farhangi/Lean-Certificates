module

public import PMix.Diffuse
public import PMix.EscapePhase
public import PMix.PhaseBook

/-! # A concentration event for the vector of exit phases -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}

open Tower Period
open scoped ComplexConjugate Classical Matrix
variable {d : ℕ}


open PMix.Wedge PMix.Cascade PMix.Window
variable {H : ℕ → Row d} {τ : ℝ} {N : ℕ} {α : Fin d → ℂ}


def exits (z : Book d) (i : Fin d) := z (Pi.single i 1)
def nearExits (α : Fin d → ℂ) (τ : ℝ) := {z : Book d | ∀ i, dist (exits z i) (α i) < τ/2}

theorem near_open (α : Fin d → ℂ) (τ : ℝ) : IsOpen (nearExits α τ) := by
  rw [nearExits,ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt
    ((continuous_apply (Pi.single i 1 : Count d)).dist continuous_const) continuous_const

theorem near_close (hτ : 0 < τ) : (record (H N) ⁻¹' nearExits α τ) ×ˢ
    (record (H N) ⁻¹' nearExits α τ) ⊆ closePairs H τ N := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩ ha
  apply away_of_small_phase hτ ha
  intro i
  have he (t : ℝ) : exits (record (H N) t) i = phase (t * H N i) := by
    rw [exits,record,Period.single]
  change dist (phase ((x-y)*H N i)) 1 < τ
  change record (H N) x ∈ nearExits α τ at hx
  change record (H N) y ∈ nearExits α τ at hy
  rw [sub_mul,dist_eq_norm,← norm_phase_sub,← dist_eq_norm,← he x,← he y]
  refine (dist_triangle _ (α i) _).trans_lt ?_
  rw [dist_comm (α i)]
  exact (add_lt_add (hx i) (hy i)).trans_eq (add_halves τ)

end PMix.Twist
