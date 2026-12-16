module
public import Katznelson.ShearDiff

@[expose] public section
noncomputable section
namespace Katznelson.Steps.Skew
open Function Set Filter Topology

variable {k : ℕ}

def skewShift (k : ℕ) (α : ℝ) : Torus k ≃ₜ Torus k :=
  (model k).symm.trans ((Homeomorph.smul (drift k α)).trans (model k))

def take (k : ℕ) (a : Stream) : Torus k := fun i => a i

theorem lift_torus (x : Torus k) : ∃ a, take k a = x := by
  refine ⟨fun i => if hi : i < k then x ⟨i,hi⟩ else 0,?_⟩
  funext i
  simp [take]

theorem skew_take (k : ℕ) (α : ℝ) (a : Stream) :
    skewShift k α (take k a) = take k (step (↑α) a) := by
  obtain ⟨x,hx⟩ := (quotient k).surjective (take k a)
  have he : (model k).symm (take k a) = (x : G k ⧸ lattice k) :=
    (model k).symm_apply_eq.mpr ((base_mk x).trans hx).symm
  change model k ((drift k α) • ((model k).symm (take k a))) = _
  rw [he]
  change base (↑(drift k α*x) : G k ⧸ lattice k) = _
  rw [base_mk]
  exact funext (drift_one α x (a := a) (congrFun hx))

theorem skew_many (k : ℕ) (α : ℝ) (a : Stream) (n : ℕ) :
    (skewShift k α)^[n] (take k a) = take k ((step (↑α))^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih,skew_take,iterate_succ_apply']

end Katznelson.Steps.Skew
end
