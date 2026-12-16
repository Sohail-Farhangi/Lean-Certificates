module
public import Katznelson.Characters

/-! Signed Bohr neighborhoods. -/
@[expose] public section
noncomputable section
namespace Katznelson
open Filter Topology

structure Box where
  d : ℕ
  pos : 0 < d
  α : Fin d → Torus
  ε : ℝ
  rad : 0 < ε

def Box.region (B : Box) : Set ℤ := {n | ∀ i, ‖n • B.α i‖ < B.ε}

theorem Box.zero (B : Box) : (0:ℤ) ∈ B.region := by
  intro i
  simpa using B.rad

def shrink (α : ℕ → Torus) (n : ℕ) : Box where
  d := n+1
  pos := by omega
  α i := α i.val
  ε := ((n : ℝ)+1)⁻¹
  rad := by positivity

theorem shrink_limit {α : ℕ → Torus} {s : ℕ → ℤ}
    (h : ∀ n, s n ∈ (shrink α n).region) (i : ℕ) :
    Tendsto (fun n => ch (s n) (α i)) atTop (𝓝 1) := by
  have hu : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n => s n • α i) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n : ℕ => ((n:ℝ)+1)⁻¹)
    · filter_upwards [eventually_ge_atTop i] with n hn
      exact (h n ⟨i,by simp [shrink]; omega⟩).le
    exact tendsto_inv_atTop_zero.comp hu
  simpa [ch, Function.comp_def] using ((ch_cont 1).tendsto _).comp he
