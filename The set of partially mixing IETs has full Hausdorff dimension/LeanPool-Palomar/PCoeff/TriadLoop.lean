module

public import PCoeff.TriadPatch

/-! # Commutator of two permutations whose supports meet at just one point -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Triad
open PMix.Sectors
open scoped Classical
variable {X Γ : Type*} {g : Γ → X → X} {U V W : Set X} {a b c x y z : X}
  {e f : Equiv.Perm X} {n : ℕ}


def loop (e f : Equiv.Perm X) := ((f.symm.trans e.symm).trans f).trans e

theorem symm_fix {x : X} (h : e x = x) : e.symm x = x :=
  e.symm_apply_eq.mpr h.symm

theorem moved (h : e x ≠ x) : e (e x) ≠ e x := fun ht ↦ h (e.injective ht)
theorem inv_moved (h : e x ≠ x) : e (e.symm x) ≠ e.symm x := by
  rw [Equiv.apply_symm_apply]
  exact fun hh ↦ h ((congrArg e hh).trans (e.apply_symm_apply x))

theorem loop_fix (h : ∀ a, e a ≠ a → f a ≠ a → a = z)
    (x : X) (hx : x ∉ ({z,e z,f z} : Set X)) : loop e f x = x := by
  simp only [mem_insert_iff,mem_singleton_iff,not_or] at hx
  simp only [loop,Equiv.trans_apply]
  by_cases hf : f x = x
  · have hh : f (e.symm x) = e.symm x := by
      by_contra hn
      have he : e x ≠ x := by
        intro he
        rw [symm_fix he] at hn
        exact hn hf
      exact hx.2.1 (e.symm_apply_eq.mp (h _ (inv_moved he) hn))
    rw [symm_fix hf,hh,Equiv.apply_symm_apply]
  have h₁ : e x = x := by_contra fun hn ↦ hx.1 (h x hn hf)
  have h₂ : e (f.symm x) = f.symm x := by_contra fun hn ↦
    hx.2.2 (f.symm_apply_eq.mp (h _ hn (inv_moved hf)))
  rw [symm_fix h₂,Equiv.apply_symm_apply,h₁]

end Triad

end PMix.Fixed
