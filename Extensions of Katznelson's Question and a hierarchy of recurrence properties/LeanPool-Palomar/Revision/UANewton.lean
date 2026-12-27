module
public import Revision.UARing

/-! Binomial polynomials for signed arguments and closure under centered substitutions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Jets

def coeff : ℕ → ℝ → ℝ
  | 0, _ => 1
  | j+1, x => coeff j x * (x-j) / (j+1)

theorem csucc (n : ℕ) (x : ℝ) : coeff (n+1) x = coeff n x * (x-n)/(n+1) := by rw [coeff]

theorem at_zero (n : ℕ) : coeff (n+1) 0 = 0 := by
  induction n with
  | zero => simp [coeff]
  | succ n ih => rw [coeff,ih,zero_mul,zero_div]

theorem pascal (n : ℕ) (x : ℝ) : coeff (n+1) (x+1) = coeff (n+1) x + coeff n x := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [coeff,ih,csucc (n+1) x,csucc n x,Nat.cast_succ]
    field_simp
    ring

theorem coeff_phase {f : ℤ → ℝ} (h : Centered f) (j : ℕ) :
    Centered (fun t => coeff (j+1) (f t)) := by
  induction j with
  | zero => simpa [coeff] using h
  | succ j ih =>
    have he := Centered.scale (((j+1:ℕ):ℝ)+1)⁻¹
      ((ih.mul h).add (Centered.scale (-((j+1:ℕ):ℝ)) ih))
    convert he using 1
    ext t
    rw [csucc (j+1)]
    ring

variable {A : Register} {J : Type} [Fintype J]

omit [Fintype J] in
def Kills (ψ : M A J →ₗ[ℝ] ℝ) (m : ℕ) (b : M A J) :=
  ∀ x ∈ I A ^ m, ψ (x • b) = 0

omit [Fintype J] in
theorem Kills.drop {ψ : M A J →ₗ[ℝ] ℝ} {m : ℕ} {b : M A J}
    (h : Kills ψ (m+1) b) (a : A.Row) : Kills ψ m ((z a - 1) • b) := by
  intro x hx
  rw [← mul_smul]
  apply h
  rw [pow_succ]
  exact Ideal.mul_mem_mul hx (Submodule.subset_span (Set.mem_range_self a))

omit [Fintype J] in
theorem identity_shift {m : ℕ} (b : ℕ → ℝ) (d : ℤ) :
    ∑ i ∈ Finset.range (m+1), coeff i ((d:ℝ)+1) * b i =
    ∑ i ∈ Finset.range (m+1), coeff i (d:ℝ) * b i +
    ∑ i ∈ Finset.range m, coeff i (d:ℝ) * b (i+1) := by
  rw [Finset.sum_range_succ',Finset.sum_range_succ' (fun i => coeff i (d:ℝ) * b i)]
  simp only [pascal,add_mul,Finset.sum_add_distrib,show ∀ y, coeff 0 y = 1 from fun _ => rfl]
  ring

end Jets

end Katznelson.Expressions
end
