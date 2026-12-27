module
public import Revision.YDInject

/-! Absorb either sign of a fixed offset using only a fixed factor in the length of the interval. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.FinitePattern
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Polynomial

def stretch (b : ℤ) : ℕ := b.natAbs+1
def width (b : ℤ) (L : ℕ) : ℕ := (L+1)*stretch b

theorem place {m L : ℕ} (hm : 0 < m) (b : ℤ) (k : Fin L)
    (i : Fin m) :
    1 ≤ b + ((k.val:ℤ)+1)*(stretch b*((i.val:ℤ)+1)) ∧
    b + ((k.val:ℤ)+1)*(stretch b*((i.val:ℤ)+1)) ≤ ((width b L*m:ℕ):ℤ) := by
  have hb : -b < (stretch b:ℤ) ∧ b < (stretch b:ℤ) := by unfold stretch; omega
  have hs : 0 < (stretch b:ℤ) := by unfold stretch; positivity
  have h₁ : (1:ℤ)*((stretch b:ℤ)*1) ≤ ((k.val:ℤ)+1)*(stretch b*((i.val:ℤ)+1)) := by
    gcongr <;> omega
  have h₂ : ((k.val:ℤ)+1)*(stretch b*((i.val:ℤ)+1)) ≤ (L:ℤ)*(stretch b*m) := by
    gcongr <;> omega
  have h₃ : (stretch b:ℤ)*1 ≤ (stretch b:ℤ)*m := by gcongr; omega
  unfold width
  push_cast
  rw [mul_assoc (L+1:ℤ),add_mul (L:ℤ),one_mul]
  simp only [one_mul,mul_one] at h₁ h₃
  omega


end Katznelson.Lifting.Averaging.FinitePattern
end
