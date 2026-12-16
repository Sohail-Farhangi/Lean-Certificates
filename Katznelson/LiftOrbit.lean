module
public import Katznelson.Model

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems NilBohr.NilSystems.Components NilBohr.Alweiss

open scoped Topology Manifold ContDiff
namespace Frame
variable {M : Nilrotation} (D : Frame M)

def orbit (u : D.G) (n : ℕ) := (fun x => u * D.φ x)^[n] 1

theorem orbit_succ (u : D.G) (n : ℕ) :
    D.orbit u (n+1) = u * D.φ (D.orbit u n) := iterate_succ_apply' ..

theorem orbit_value (u : D.G) (n : ℕ) : D.p (D.orbit u n) * D.b^n = (D.p u * D.b)^n := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    rw [orbit_succ,map_mul,D.rule,pow_succ',pow_succ' (D.p u * D.b),← ih]
    group

theorem orbit_proj (u : D.G) (n : ℕ) :
    (↑(D.p (D.orbit u n)) : M.G ⧸ M.Γ) = (↑((D.p u * D.b)^n) : M.G ⧸ M.Γ) := by
  rw [← D.orbit_value,QuotientGroup.eq,inv_mul_cancel_left]
  exact M.Γ.pow_mem D.hb n

theorem orbit_lift {u : D.G} {T : (D.G ⧸ D.lattice) ≃ₜ (D.G ⧸ D.lattice)}
    (hT : ∀ x : D.G, T x = (↑(u * D.φ x) : D.G ⧸ D.lattice)) (n : ℕ) :
    T^[n] (↑(1:D.G)) = (↑(D.orbit u n) : D.G ⧸ D.lattice) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih,hT,orbit_succ]

def down : D.G ⧸ D.lattice → M.G ⧸ M.Γ :=
  cosets D.p (by
    intro x y h
    rw [← map_inv,← map_mul]
    exact h)

theorem down_cont : Continuous D.down := cosets_cont D.p (by
  intro x y h
  rw [← map_inv,← map_mul]
  exact h) D.localMap.continuous

theorem orbit_down (g v : M.G) {u : D.G} {q : ℕ} (h : D.p u * D.b = (g⁻¹*v*g)^q)
    (n : ℕ) :
    g • D.down (↑(D.orbit u n)) = (↑(v^(q*n)*g) : M.G ⧸ M.Γ) := by
  change g • (↑(D.p (D.orbit u n)) : M.G ⧸ M.Γ) = _
  rw [D.orbit_proj,h,← pow_mul]
  change (↑(g * ((g⁻¹*v*g)^(q*n))) : M.G ⧸ M.Γ) = _
  congr 1
  generalize q*n = k
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,← mul_assoc,ih,pow_succ]; group

end Frame

end Katznelson.Flag
end
