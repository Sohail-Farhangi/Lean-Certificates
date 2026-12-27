module
public import Revision.XBJoint

/-! The rational root ideal is a direct summand of the additive group. -/
@[expose] public section
noncomputable section
namespace Katznelson.Layers
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions RightGroup Filter

theorem projection {g : R} (h : g ≠ 0) :
    ∃ L : R →+ R, (∀ v, g ∣ L v) ∧ ∀ v, g ∣ v → L v = v := by
  let T := LinearMap.mul ℚ R g
  have hinj : Injective T := fun _ _ e => mul_left_cancel₀ h e
  obtain ⟨M,hM⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨(T.comp M).toAddMonoidHom,fun v => ⟨M v,rfl⟩,?_⟩
  rintro _ ⟨u,rfl⟩
  change T ((M.comp T) u) = T u
  rw [hM]
  rfl

def Good (g : R) (u : Filter ℤ) : Prop :=
  ∀ q : R, g ∣ q → ∀ m : ℕ, 0 < m →
    ∀ᶠ n : ℤ in u, ∃ a : ℤ, q.eval (n:ℚ) = a ∧ (m:ℤ) ∣ a

def value (q : R) (n : ℤ) : ℤ := ⌊q.eval (n:ℚ)⌋

theorem Good.integral {g : R} {u : Filter ℤ} (hu : Good g u) {q : R} (hq : g ∣ q) :
    ∀ᶠ n : ℤ in u, q.eval (n:ℚ) = (value q n : ℚ) := by
  filter_upwards [hu q hq 1 one_pos] with n hn
  obtain ⟨a,ha,_⟩ := hn
  simp [value,ha]

end Katznelson.Layers
end
