module
public import Katznelson.ProbeRow
public import Katznelson.Crossing

/-! A separated drift profile forces distinct sites even after arbitrary short corrections. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

open Channels
variable {I Y : Type} [Fintype I] [AddCommGroup Y] {c : I → ℝ} {a : I → Y}
    {L W k : ℕ}

theorem cost_abs (hc : ∀ i, |c i| ≤ 1) (v : I → ℤ) :
    |span v c| ≤ (length v:ℝ) := by
  apply (abs_sum_le_sum_abs _ _).trans
  unfold length
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro i _
  rw [zsmul_eq_mul,abs_mul]
  have h : ((v i).natAbs : ℝ) = |(v i:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [h]
  exact mul_le_of_le_one_right (abs_nonneg _) (hc i)

theorem separate (hc : ∀ i, |c i| ≤ 1) (hf : Free a (2*(L+W)))
    (v w : Fin k → I → ℤ) (hv : ∀ i, length (v i) ≤ L)
    (hw : ∀ i, length (w i) ≤ W)
    (hs : ∀ i j, i < j → span (v i) c + 2*W < span (v j) c)
    (y : Y) : Function.Injective (fun i => y + span (v i + w i) a) := by
  have h (i j : Fin k) (hij : i < j) : span (v i + w i) a ≠ span (v j + w j) a := by
    intro he
    have hl (b : Fin k) : length (v b+w b) ≤ L+W :=
      (length_add _ _).trans (Nat.add_le_add (hv b) (hw b))
    have hu := hf (v i + w i - (v j+w j)) ((length_sub _ _).trans
      ((Nat.add_le_add (hl i) (hl j)).trans (by omega))) (by rw [span_sub,he,sub_self])
    have hg := congrArg (fun b => span b c) (sub_eq_zero.mp hu)
    rw [span_add,span_add] at hg
    have hb (b : Fin k) : |span (w b) c| ≤ (W:ℝ) :=
      (cost_abs hc _).trans (by exact_mod_cast hw b)
    linarith [hs i j hij,(abs_le.mp (hb i)).2,(abs_le.mp (hb j)).1]
  intro i j h'
  rcases lt_trichotomy i j with hi|hi|hi
  · exact (h i j hi (add_left_cancel h')).elim
  · exact hi
  exact (h j i hi (add_left_cancel h'.symm)).elim

end Katznelson.Probes
end
