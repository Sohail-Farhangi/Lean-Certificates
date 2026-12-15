module

public import NilBohr.LeibmanFiltration

/-!
# Leibman's group property for polynomial maps

For a common difference bound `d`, take as generators at index `i`
the maps killed by `d-i` differences. Products and inverses at index
zero then vanish after a bounded number of differences. The same proof
for sequences starts with translates of unit-step differences.
-/

@[expose] public section
namespace NilBohr.Malcev

open Leibman
open NilSystems.Components

variable {A G : Type} [AddCommMonoid A] [Group G]

namespace Leibman

theorem vanish_one (k : ℕ) : Vanish k (1 : A → G) := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro u
    rw [show D u (1 : A → G) = 1 by funext x; simp [D]]
    exact ih

theorem vanish_mono {k l : ℕ} {f : A → G} (h : Vanish k f) (hle : k ≤ l) :
    Vanish l f := by
  induction k generalizing l f with
  | zero =>
    rw [show f = 1 from funext h]
    exact vanish_one _
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l => exact fun u => ih (h u) (by omega)

def generators (d i : ℕ) (f : A → G) : Prop := i ≤ d ∧ Vanish (d-i) f

theorem of_level [Group.IsNilpotent G] {d : ℕ} {f : A → G}
    (hf : Level (generators d) 0 f) : Poly f := by
  apply level_poly d (fun _ _ h => h.1) _ hf
  rintro u i g ⟨hi,hg⟩
  rcases hi.eq_or_lt with hi | hi
  · rw [hi,Nat.sub_self] at hg
    rw [show g = 1 from funext hg,show D u (1 : A → G) = 1 by funext x; simp [D]]
    exact .unit _
  · have he : d - i = d - (i+1) + 1 := by omega
    rw [he] at hg
    exact .gen ⟨hi,hg u⟩

theorem at_zero {d : ℕ} {f : A → G} (hf : Vanish d f) : Level (generators d) 0 f :=
  .gen ⟨Nat.zero_le _,hf⟩

end Leibman

theorem Poly.mul [Group.IsNilpotent G] {f g : A → G} (hf : Poly f) (hg : Poly g) :
    Poly (f * g) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  exact of_level ((at_zero (vanish_mono hi (Nat.le_add_right i j))).mul
    (at_zero (vanish_mono hj (Nat.le_add_left j i))))

theorem Poly.inv [Group.IsNilpotent G] {f : A → G} (hf : Poly f) : Poly (f⁻¹) := by
  obtain ⟨i,hi⟩ := hf
  exact of_level (at_zero hi).inv

/-- For natural sequences the unit step suffices. All translates of the
same unit-step derivative have the same index. An arbitrary difference
telescopes into a product of translates of the next derivative. -/
theorem poly_nat [Group.IsNilpotent G] {f : ℕ → G} (hf : PolynomialOrbit f) : Poly f := by
  obtain ⟨d,hd⟩ := hf
  let S : ℕ → (ℕ → G) → Prop :=
    fun i g => i ≤ d ∧ ∃ b : ℕ, g = fun n => diff^[i] f (n+b)
  have hf0 : Level S 0 f := .gen ⟨Nat.zero_le _,0,rfl⟩
  apply level_poly d (fun _ _ h => h.1) _ hf0
  rintro u i g ⟨hi,b,rfl⟩
  rcases hi.eq_or_lt with hi | hi
  · subst i
    rw [show D u (fun n => diff^[d] f (n+b)) = 1 by funext x; simp [D,hd]]
    exact .unit _
  · induction u with
    | zero =>
      rw [show D 0 (fun n => diff^[i] f (n+b)) = 1 by funext x; simp [D]]
      exact .unit _
    | succ u ih =>
      have he : D (u+1) (fun n => diff^[i] f (n+b)) =
          (fun n => diff^[i+1] f (n+(u+b))) * D u (fun n => diff^[i] f (n+b)) := by
        funext x
        simp only [D,Pi.mul_apply,Function.iterate_succ_apply',diff]
        rw [show x + (u+1) + b = x + (u+b) + 1 by omega,
          show x + u + b = x + (u+b) by omega, mul_assoc, inv_mul_cancel_left]
      rw [he]
      exact Level.mul (.gen ⟨hi,u+b,rfl⟩) ih

end NilBohr.Malcev
