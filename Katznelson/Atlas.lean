module
public import Katznelson.CloudBound

/-! Parameter order for the random table. The number of complex
probes is chosen before the norm threshold, then the row count
is allowed to grow without bound. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset
variable {n M s N J U P R : ℕ}

variable (H : Rows n M s)

def Atlas (z : H.Seed P) (U R : ℕ) (ν : ℝ) :=
  ∃ g : Fin n → H.Frame → ℝ, ∀ i x y e, H.Edge i z U R x y e →
    |g i y - g i x - (e:ℝ)| ≤ ν

theorem atlas_exists (n U : ℕ) {ν : ℝ} (hν : 0 < ν) :
    ∃ P : ℕ, 0 < P ∧ ∀ R M₀ : ℕ, ∃ M : ℕ, M₀ ≤ M ∧ 3*n ≤ M ∧
      ∀ s : ℕ, ∀ H : Rows n M s, ∃ z : H.Seed P, H.Atlas z U R ν := by
  obtain ⟨C,hC⟩ := exists_nat_gt (((2:ℝ)*U+1)/ν)
  have hc : 0 < C := by exact_mod_cast (show (0:ℝ) < C from lt_trans (by positivity) hC)
  have hc' : 2*U+1 < ν*(C:ℝ) := by rw [mul_comm ν]; exact (div_lt_iff₀ hν).mp hC
  let P := 24*(30*n+14)*C+1
  refine ⟨P,Nat.succ_pos _,fun R M₀ => ?_⟩
  let b := 2 + 4*C + 3*n + (2*U+1) + 2*(4*(R+16)+1)^2 + M₀
  let J := b^2
  let N := C*J
  let M := 4*N
  have hb : 2 ≤ b := by unfold b; omega
  have hJ : b ≤ J := by unfold J; nlinarith
  have hN : J ≤ N := Nat.le_mul_of_pos_left _ hc
  have hM : b ≤ M := by unfold M; omega
  have hu : 2*U+1 ≤ b := by unfold b; omega
  have hn : 3*n ≤ b := by unfold b; omega
  refine ⟨M,le_trans (show M₀ ≤ b by unfold b; omega) hM,hn.trans hM,fun s H => ?_⟩
  have he := H.counted_tape (J := J) (N := N) hb (by unfold b; omega) hc (by omega)
    hu rfl rfl rfl (show 24*(30*n+14)*C < P by unfold P; omega)
  have hs : (4*(R+16)+1)^2*b ≤ N/2+1 := by
    have := Nat.mul_le_mul_right b (show 2*(4*(R+16)+1)^2 ≤ b by unfold b; omega)
    rw [mul_assoc,← sq] at this
    change 2*((4*(R+16)+1)^2*b) ≤ J at this
    omega
  obtain ⟨z,hz⟩ := H.screen_exists hs he
  have hm : J*(2*U+1)+2*U ≤ M^2 := by
    have hu' := hu.trans (hJ.trans hN)
    unfold M
    nlinarith [Nat.mul_le_mul hN hu']
  have hg : (J:ℝ)*(2*U+1) ≤ ν*N := by
    unfold N
    rw [Nat.cast_mul,← mul_assoc,mul_comm _ (J:ℝ)]
    exact mul_le_mul_of_nonneg_left hc'.le (by positivity)
  choose g gh using fun i => heights (show 0 < N by omega) hν
    (H.edge_bound) H.edge_rev (H.trace_limit hz le_rfl (by omega) hm hg i)
  exact ⟨z,g,gh⟩

end Katznelson.FiniteRotation.Rows
end
