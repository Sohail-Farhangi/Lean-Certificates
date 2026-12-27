module
public import Revision.XEStability

/-! A topological commutator depth defined through closed subgroups. The ambient multiplication need be continuous only in the first argument. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive

variable {G : Type} [TopologicalSpace G] [Group G]

def bracket (g h : G) := g*h*g⁻¹*h⁻¹

def Deep : ℕ → G → Prop
  | 0, _ => True
  | n+1, g => ∀ H : Subgroup G, IsClosed (H : Set G) →
      (∀ a, Deep n a → ∀ b, bracket a b ∈ H) → g ∈ H

theorem deeper {n : ℕ} {a : G} (ha : Deep n a) (b : G) : Deep (n+1) (bracket a b) :=
  fun _ _ h => h _ ha b

omit [TopologicalSpace G] in
theorem adjust (g h k : G) (hg : Commute g k) (hh : Commute h k) :
    bracket g (k*h) = bracket g h := by
  rw [bracket,bracket,hh.symm.eq,← mul_assoc g h k,mul_assoc (g*h) k g⁻¹,
    hg.inv_left.symm.eq]
  group


end Katznelson.Progression
end
