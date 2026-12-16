module
public import Katznelson.BatchCount
public import Katznelson.BatchEstimate
public import Katznelson.BlockLength

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Table
open Finset Classical

variable {M n K D C P : ℕ} {ε : ℝ}

def Works (z : Paint n M P) [NeZero M] (s : Rates n) (K D : ℕ) (r ε : ℝ) :=
  ∀ j : Fin n, ∃ g : V n M → ℝ, ∀ x y d, Region z s K D r j x →
    Region z s K D r j y → Move s x y d → |g y - g x - (d j:ℝ)| ≤ ε

theorem construct [NeZero M] (s : Rates n)
    (hc : 0 < C) (he : 0 < ε) (hc' : 2*(((K+D:ℕ):ℝ)+1)+1 ≤ ε*C)
    (hp : 100000*(n+1)*C < P)
    (hm : 8*C ≤ M) (hn : n ≤ M) (hu : 2*(K+D)+3 ≤ M)
    {b : ℕ} (hb : 2 ≤ b) (hb' : b^8 ≤ M) (hm' : M < (b+1)^8)
    (hsmall : 16*(20*2^n+1)^2 ≤ b)
    (hcost : (K:ℝ)*(8+cost n)+2*cost n ≤ b)
    {r : ℝ} (h0 : 0 ≤ r) (hr : r^4 ≤ M) :
    ∃ z : Paint n M P, Works z s K D r ε := by
  let J := M/(4*C)
  let N := C*J
  let R := 2^n * (5*b^2)
  obtain ⟨hj,hj',ht,hM⟩ : 0 < J ∧ J ≤ N ∧ 4*N ≤ M ∧ M ≤ 8*N := batches hc hm
  have ha : J*(2*(K+D+1)+1)+2*(K+D+1) < M^2 := by
    have hu' : 2*(K+D+1)+1 ≤ M := by omega
    have hh := Nat.mul_le_mul (show 4*J ≤ M by omega) hu'
    nlinarith
  have hcnt := counted (N := N) (U := K+D) hb hm' (by omega) (by omega) hn (by omega)
    (by omega) hj (by rw [mul_assoc]; exact hM) hp
  have hs := small_count hb hb' hM hsmall
  obtain ⟨z,hz⟩ := screen_exists s ha (by omega : 2*N ≤ M) hs hcnt
  have hR : 2^n*(r+K*(8+cost n)+2*cost n) ≤ (R:ℝ) := by
    rw [add_assoc]
    exact radius hb hm' hr hcost
  have hg : (J:ℝ)*(2*((K:ℝ)+D+1)+1) ≤ ε*N := by
    rw [Nat.cast_add] at hc'
    unfold N
    rw [Nat.cast_mul,← mul_assoc,mul_comm _ (J:ℝ)]
    exact mul_le_mul_of_nonneg_left hc' (by positivity)
  refine ⟨z,fun j => ?_⟩
  obtain ⟨g,hg'⟩ := heights (by omega : 0 < N) he edge_bound edge_rev
    (limited hz (by omega) hg h0 hR j)
  exact ⟨g,fun x y d hx hy hd => hg' _ _ _ ⟨hx,hy,d,hd,rfl⟩⟩

end Katznelson.FiniteRotation.Table
end
