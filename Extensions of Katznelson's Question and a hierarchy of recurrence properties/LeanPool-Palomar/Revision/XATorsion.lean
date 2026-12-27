module
public import Revision.XATop

/-! A polynomial from a divisible group which is constant up to bounded torsion is constant. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {p q : A → B} {d : ℕ}

theorem constant_mod (hd : Divided A) (hp : Fits d p) {m : ℕ} (hm : 0 < m)
    (h : ∀ a, m • p a = m • p 0) (x : A) : p x = p 0 := by
  induction d generalizing p x with
  | zero => exact fits_zero.mp hp _
  | succ d ih =>
    have h1 : Fits 1 p := by
      rw [Fits]
      intro a
      apply fits_zero.mpr
      apply ih (hp a)
      intro b
      simp only [inc_def,smul_sub,h (b+a),h b,h (0+a)]
    obtain ⟨a,rfl⟩ := hd x m hm
    have ht := congrFun (inc_nsmul h1 a m) 0
    simpa [inc_def,smul_sub,h a,sub_eq_zero] using ht

theorem dividedQ (V : Type) [AddCommGroup V] [Module ℚ V] : Divided V := by
  intro x m hm
  refine ⟨(m:ℚ)⁻¹ • x,?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℚ,smul_inv_smul₀ (by positivity)]


end Katznelson.Additive
end
