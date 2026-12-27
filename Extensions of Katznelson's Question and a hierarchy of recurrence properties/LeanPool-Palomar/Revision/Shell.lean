module
public import Revision.Cylinder
public import Katznelson.SphereReset

/-! Different phase speeds on the two solid tori of the sphere. -/
@[expose] public section
noncomputable section
namespace Katznelson.Sampler
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory


variable {r : Time × Torus → Spin}

def dial (s : ℝ) : Time := clip (2*s)

theorem dial_high {s : ℝ} (hs : 1/2 ≤ s) : dial s = 1 := by
  apply Subtype.ext
  change max 0 (min 1 (2*s)) = (1 : ℝ)
  rw [min_eq_left (by linarith),max_eq_right zero_le_one]

theorem dial_zero : dial 0 = 0 := by simp [dial]

def blend (r : Time × Torus → Spin) (N : ℕ) (x : Params) : Spin :=
  r (dial (1-x.1.val),x.2.1) * r (dial x.1.val,N • x.2.2)

theorem blend_cont (hr : Continuous r) (N : ℕ) : Continuous (blend r N) := by
  unfold blend dial
  exact (hr.comp ((clip_cont.comp (by fun_prop)).prodMk continuous_snd.fst)).mul
    (hr.comp ((clip_cont.comp (by fun_prop)).prodMk (continuous_snd.snd.nsmul _)))

theorem sampler (hr : Continuous r) (h0 : ∀ u, r (0,u) = 1) (N : ℕ) :
    ∃ a : Spin → Spin, Continuous a ∧ ∀ x, a (flatten x) = blend r N x := by
  apply compact_descent flatten_cont flatten_onto (blend_cont hr N)
  intro x y h
  obtain ⟨he,hu,hv⟩ := flatten_fiber x y h
  unfold blend
  rw [← he]
  congr 1
  · by_cases hx : x.1 = 1
    · simp [hx,dial_zero,h0]
    rw [hu hx]
  by_cases hx : x.1 = 0
  · simp [hx,dial_zero,h0]
  rw [hv hx]

end Katznelson.Sampler
end
