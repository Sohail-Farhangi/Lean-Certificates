module
public import Katznelson.SquareLimit

@[expose] public section
noncomputable section
namespace Katznelson.Steps
open Function Set Filter Topology

def cross (α : ℝ) (m : ℕ) (p : UnitAddCircle × UnitAddCircle) :=
  p.2 + (curve α m).2 - m • p.1

theorem cross_val (α : ℝ) (m n : ℕ) :
    cross α m (curve α n) = ↑((((n:ℝ)-m)^2*α):ℝ) := by
  simp only [cross,curve,← AddCircle.coe_nsmul,nsmul_eq_mul,← AddCircle.coe_add,
    ← AddCircle.coe_sub]
  ring_nf

theorem difference {α : ℝ} {q : ℕ} {c : ℤ → Fin q} (hc : Proper (band 2 α) c)
    {m n : ℕ} (he : c n = c m)
    (ht : 1/4 < ‖cross α m (curve α n)‖) : False := by
  rw [cross_val] at ht
  rcases le_total m n with h|h
  · have hn : 1/4 < ‖(↑(((n-m:ℕ):ℝ)^2*α) : UnitAddCircle)‖ := by rwa [Nat.cast_sub h]
    have hp : 0 < n-m := Nat.pos_of_ne_zero fun e => by norm_num [e] at hn
    exact hc _ ⟨hp,hn.le⟩ hp m (by rw [show (m:ℤ)+↑(n-m:ℕ) = n by omega];exact he)
  have hn : 1/4 < ‖(↑(((m-n:ℕ):ℝ)^2*α) : UnitAddCircle)‖ := by
    rwa [Nat.cast_sub h,sub_sq_comm]
  have hp : 0 < m-n := Nat.pos_of_ne_zero fun e => by norm_num [e] at hn
  exact hc _ ⟨hp,hn.le⟩ hp n (by rw [show (n:ℤ)+↑(m-n:ℕ) = m by omega];exact he.symm)

end Katznelson.Steps
end
