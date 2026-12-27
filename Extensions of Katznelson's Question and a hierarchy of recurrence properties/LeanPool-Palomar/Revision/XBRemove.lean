module
public import Revision.XATensor
public import Revision.XADrop
public import Revision.XAProduct
public import Revision.XATorsion

/-! Recover the highest-degree term by scaling in the rational source, not in the compact target. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions

variable {B : Type} [AddCommGroup B] {p : R → B} {d : ℕ}

theorem pull_top (hp : Fits (d+1) p) :
    ∃ L : M (Fin (d+1)) →+ B, Fits d (p - L ∘ tensorPower (Fin (d+1))) := by
  let F := functional (polar hp) 0
  let m := (d+1).factorial
  let L := F.comp (smulAddHom ℚ (M (Fin (d+1))) ((m:ℚ)⁻¹))
  refine ⟨L,lower_degree (dividedQ R) hp ((fits_power _).map L) ?_⟩
  intro x
  have hn := Nat.factorial_pos (d+1)
  change m • F ((m:ℚ)⁻¹ • tensorPower (Fin (d+1)) x) = _
  rw [← map_nsmul,← Nat.cast_smul_eq_nsmul ℚ,smul_inv_smul₀
    (by exact_mod_cast hn.ne' : (m:ℚ) ≠ 0)]
  exact (evaluate_tensor (polar hp) 0 (fun _ => x)).trans (polar_diag hp x)


end Katznelson.Additive
end
