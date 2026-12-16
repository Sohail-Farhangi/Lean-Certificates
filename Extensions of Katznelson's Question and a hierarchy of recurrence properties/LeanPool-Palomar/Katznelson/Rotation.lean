module
public import Katznelson.Sphere

/-! The cyclic sphere lemma with arbitrary finite index types and
all signed powers of the generating rotation. -/
@[expose] public section
noncomputable section
namespace Katznelson
open Spin UnitVector
variable {ι : Type} [Fintype ι]

def twist (s : ℕ) (b : ℤ) := rot (b • root s)

@[simp] theorem twist_zero (s : ℕ) : twist s 0 = 1 := by simp [twist]
@[simp] theorem twist_one (s : ℕ) : twist s 1 = rot (root s) := by simp [twist]
theorem twist_add (s : ℕ) (b c : ℤ) : twist s (b+c) = twist s b * twist s c := by
  rw [twist,twist,twist,add_smul,rot_add]

def enumerate (x : UnitVector ι) : CS (Fintype.card ι) :=
  ⟨fun i => x.val ((Fintype.equivFin ι).symm i),by
    rw [Equiv.sum_comp (Fintype.equivFin ι).symm (fun j => ‖x.val j‖^2)]
    exact x.property⟩

theorem finite_sphere (ι : Type) [Fintype ι] [Nonempty ι]
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ s : ℕ, 2 ≤ s ∧ m ∣ s ∧ ∃ f : UnitVector ι → Spin, Continuous f ∧
      ∀ (b : ℤ) (x : UnitVector ι), f (turn (b • root s) x) = twist m b * f x := by
  have hp : 0 < m := by omega
  obtain ⟨n,⟨F⟩⟩ := Sphere.induction_map (Fintype.card_pos (α := ι)) m hp
  have hn : 0 < m^n := by positivity
  refine ⟨m*m^n,by nlinarith,dvd_mul_right _ _,F.f ∘ enumerate,
    F.cont.comp ((continuous_pi fun i => coord ((Fintype.equivFin ι).symm i)).subtype_mk _),?_⟩
  intro b x
  have he : (m*m^n) • (b • root (m*m^n)) = 0 := by
    rw [smul_comm,root_order (by positivity),smul_zero]
  change F.f (turn _ (enumerate x)) = _
  rw [F.equiv _ he,smul_comm (m^n),Sphere.root_link hp hn]
  rfl

end Katznelson
end
