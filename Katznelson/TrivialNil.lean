module
public import Katznelson.Pointed

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems NilBohr.NilSystems.Components NilBohr.Alweiss

open scoped Topology Manifold ContDiff
/-- A base case for enumerating nonempty compact families. -/
theorem trivial_nil : Nonempty Nilrotation := by
  let E := Fin 0 → ℝ
  let G := Multiplicative E
  let : ChartedSpace E G := inferInstanceAs (ChartedSpace E E)
  let : IsManifold 𝓘(ℝ, E) ∞ G := inferInstanceAs (IsManifold 𝓘(ℝ,E) ∞ E)
  have hm : (fun p : G × G => p.1*p.2) = fun _ => (1:G) := funext fun _ => Subsingleton.elim _ _
  have hi : (fun x : G => x⁻¹) = fun _ => (1:G) := funext fun _ => Subsingleton.elim _ _
  have : LieGroup 𝓘(ℝ, E) ∞ G := {
    contMDiff_mul := by rw [hm]; exact contMDiff_const
    contMDiff_inv := by rw [hi]; exact contMDiff_const }
  let Γ : Subgroup G := ⊤
  have : DiscreteTopology Γ := by infer_instance
  have : CompactSpace (G ⧸ Γ) := by infer_instance
  exact ⟨{ E := E, G := G, Γ := Γ, g := 1 }⟩

end Katznelson.Flag
end
