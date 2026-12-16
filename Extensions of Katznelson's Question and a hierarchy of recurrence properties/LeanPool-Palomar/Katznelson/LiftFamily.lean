module
public import Katznelson.LiftActs

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems.Components

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G] [Group.IsNilpotent H]

theorem lift_family (p : G →* H) (hp : IsLocalHomeomorph p)
    {Γ : Subgroup H} {b : H} (hb : b ∈ Γ) (φ : G →* G) (hc : Continuous φ)
    (he : ∀ x, p (φ x) = b * p x * b⁻¹) :
    ∃ a : Actions (Option (Γ.comap p)) (Γ.comap p), a.A none = φ ∧
      ∀ (t : Γ.comap p) x, a.A (some t) x = t.val * x * t.val⁻¹ := by
  let A : Option (Γ.comap p) → G →* G
    | none => φ
    | some t => (MulAut.conj t.val).toMonoidHom
  let g : Option (Γ.comap p) → H
    | none => b
    | some t => p t.val
  have hmem (i) : g i ∈ Γ := by
    cases i with
    | none => exact hb
    | some t => exact t.property
  have ha (i) : Continuous (A i) := by
    cases i with
    | none => exact hc
    | some t => exact (continuous_const.mul continuous_id).mul continuous_const
  have hf (i x) : p (A i x) = g i * p x * (g i)⁻¹ := by
    cases i with
    | none => exact he x
    | some t => simp [A,g]
  have hs (i x) (h : x ∈ Γ.comap p) : A i x ∈ Γ.comap p := by
    change p (A i x) ∈ Γ
    rw [hf]
    exact Γ.mul_mem (Γ.mul_mem (hmem i) h) (Γ.inv_mem (hmem i))
  exact ⟨⟨A,ha,hs,lifted_dies p hp A ha g hf⟩,rfl,fun _ _ => rfl⟩

end Katznelson.Flag
end
