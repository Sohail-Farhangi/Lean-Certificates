module
public import Katznelson.MatchTube
public import Katznelson.MatchNear

/-! Any way of choosing largest signed coordinates is locally stable away from a small exceptional fraction of each translated sample list. -/
@[expose] public section
noncomputable section
namespace Katznelson.Pairing
open Finset MeasureTheory Spacer
open scoped ENNReal Quaternion

open Palette

def Safe (r : ℝ) (x : Spin) := ∀ y, dist x y < r → label x = label y

theorem danger {r : ℝ} {x : Spin} (h : ¬Safe r x) (z : Spin) (hz : dist x z < r) :
    z ∈ tube (4*r) := by
  unfold Safe at h
  push Not at h
  obtain ⟨y,hy,he⟩ := h
  have a : signed x.val (label y) ≤ signed x.val (label x) := (widest x).choose_spec _
  have b : signed y.val (label x) ≤ signed y.val (label y) := (widest y).choose_spec _
  have h1 := sign_bound (label x) z y
  have h2 := sign_bound (label y) y z
  have h3 := sign_bound (label x) x z
  have h4 := sign_bound (label y) z x
  refine Set.mem_iUnion.mpr ⟨⟨(label x,label y),he⟩,?_⟩
  change |signed z.val (label x) - signed z.val (label y)| ≤ 4*r
  rw [dist_comm z y] at h1
  rw [dist_comm z x] at h4
  have h5 := dist_triangle y x z
  rw [dist_comm y x] at h5
  rw [abs_le]
  constructor <;> linarith

theorem unstable {m : ℕ} {f : Fin m → Spin} {δ α r : ℝ}
    (hm : 0 < m) (hf : Coupled law f δ α) (hr : δ ≤ r) (hs : law.real (tube (4*r)) < α)
    (u v : Spin) (C : Finset (Fin m))
    (hC : ∀ i ∈ C, ¬Safe r (twist u v (f i))) : (C.card:ℝ) ≤ 2*α*m := by
  have h := volume hf u v C (tube_meas (4*r))
    (fun i hi z hz => danger (hC i hi) z (hz.trans_le hr))
  rw [div_le_iff₀ (by positivity : (0:ℝ) < m)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

end Katznelson.Pairing
end
