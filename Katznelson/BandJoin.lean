module
public import Katznelson.BandRatio

/-! Fourier decomposition on the product of an arbitrary finite collection of ranks. The mask samples are independent conditional on a common band. -/
@[expose] public section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]
  {G U : I → Type} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] [∀ i, Fintype (U i)]

def part (ψ : Dual (∀ i, G i)) (i : I) : Dual (G i) :=
  ψ.compAddMonoidHom (AddMonoidHom.single G i)

omit [∀ i, Fintype (G i)] in
theorem decompose (ψ : Dual (∀ i, G i)) (v : ∀ i, G i) :
    ψ v = ∏ i, part ψ i (v i) := by
  have aux (t : Finset I) :
      ψ (∑ i ∈ t, Pi.single i (v i)) = ∏ i ∈ t, part ψ i (v i) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]
      rfl
  simpa only [univ_sum_single] using aux univ

variable {B : ℕ} {β : ℝ}

def simultaneous (s : ∀ i, Fin B → U i → G i) (b : Fin B) (t : ∀ i, U i) :=
  fun i => s i b (t i)

def Fair {X T : Type} [AddCommGroup X] [Fintype T] (s : Fin B → T → X) (β : ℝ) :=
  ∀ ψ, Curve β (fun b => eigen (s b) ψ)

omit [∀ i, Fintype (G i)] in
theorem joint {s : ∀ i, Fin B → U i → G i} (h : ∀ i, Fair (s i) β) :
    Fair (simultaneous s) β := by
  intro ψ
  have he : (fun b => eigen (simultaneous s b) ψ) =
      fun b => ∏ i, eigen (s i b) (part ψ i) := by
    funext b
    simp only [eigen,decompose ψ,simultaneous]
    exact mean_pi (fun i v => part ψ i (s i b v))
  rw [he]
  exact product (f:=fun i b => eigen (s i b) (part ψ i)) (fun i => h i (part ψ i))

end Katznelson.Channels
end
