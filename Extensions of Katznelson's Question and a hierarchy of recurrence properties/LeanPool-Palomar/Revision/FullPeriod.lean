module
public import Revision.HaarPhase
public import Revision.GridSum
public import Revision.PowerMap

/-! Proof of (19.8) for every dilation divisible by one fixed integer. -/
@[expose] public section
noncomputable section
namespace Katznelson.Sampler
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory


theorem whole_period (L : Finset C(Spin,ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∃ (B : ℕ) (a : Spin → Spin), 0 < B ∧ Continuous a ∧
      ∀ (p N : ℕ), 0 < p → 0 < N → B ∣ N →
      ∀ P : Spin → Spin, ∀ E : Spin → Spin, (∀ t z, E (rot t*z) = rot (N • t)*E z) →
        ∀ F ∈ L, ∀ z,
        |mean (fun i : Fin (p*N) => F (P (E (rot (grid i)*z)) * a (rot (grid i)*z))) -
          ∫ y, F y ∂law| < ε := by
  obtain ⟨m,a,s,hm,ha,⟨B,hB,hs⟩,hu,h⟩ := two_speeds L (half_pos he)
  refine ⟨B,a,hB,ha,fun p N hp hN hd P E hE F hF z => ?_⟩
  let f (t : Torus) := F (P (E (rot t*z)) * a (rot t*z))
  have hx (j : Fin m) : N • s z j = 0 := by
    obtain ⟨k,rfl⟩ := hd
    obtain ⟨l,hl⟩ := hs z j
    rw [hl,smul_comm,mul_comm B,mul_smul,root_order hB,smul_zero,smul_zero]
  have hh (t : Torus) : |mean (fun j => f (s z j + t)) - ∫ y, F y ∂law| ≤ ε/2 := by
    have hv := h F hF (rot t*z) (P (E (rot t*z)))
    simpa only [f,rot_add,mul_assoc,hE,smul_add,hx,zero_add,hu] using hv
  have hv := mean_bound (Nat.mul_pos hp hN)
    (fun i : Fin (p*N) => mean (fun j => f (s z j + grid i))) (fun i => hh _)
  have ht (j : Fin m) :
      mean (fun i : Fin (p*N) => f (s z j + grid i)) =
        mean (fun i : Fin (p*N) => f (grid i)) := by
    obtain ⟨k,hk⟩ := grid_multiple (Nat.mul_pos hp hN) hB
      (hd.trans (dvd_mul_left _ _)) (hs z j)
    rw [hk,grid_shift (Nat.mul_pos hp hN)]
  rw [mean_swap (fun (i : Fin (p*N)) (j : Fin m) => f (s z j + grid i))] at hv
  simp only [ht,mean_const hm] at hv
  exact hv.trans_lt (half_lt_self he)

end Katznelson.Sampler
end
