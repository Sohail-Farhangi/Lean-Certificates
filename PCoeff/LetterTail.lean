module

public import PCoeff.SideSplit
public import PCoeff.CentreSum

/-! # Separating out centers with a large single-letter roof -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

namespace Gauge
open Real
open scoped Classical
variable {ι : Type*} (G : Gauge ι) {p q : ℝ} {m n : ℕ}

variable {l : ℕ}


variable {E : Set (Word ι (m+1+l))} {b L : ℝ}

theorem cost_one (h : ∀ j, G.mass (Set.univ : Set (Word ι j)) G.b ≤ 1)
    (E : Set (Word ι (m+1+l))) (c : Word ι 1) :
    G.cost (m:=m) (l:=l) E c G.b ≤ 1 := by
  have hp := right_mem_Icc.mpr G.ab.le
  have hb := G.cost_split (m:=m) h E c (Set.univ : Set (Word ι l)) (le_refl (0:ℝ))
    (by simp)
  rw [add_zero] at hb
  exact hb.trans (h l)

theorem letter_tail (h : ∀ j, G.mass (Set.univ : Set (Word ι j)) G.b ≤ 1)
    (E : Set (Word ι (m+1+l))) (hL : 0 ≤ L)
    (he : ∀ c : Word ι 1, G.roof 1 c ≤ b → G.cost (m:=m) (l:=l) E c G.b ≤ L) :
    G.mass E G.b ≤ G.K^2*(L + G.mass (Set.univ : Set (Word ι 1)) G.a *
      exp ((G.a-G.b)*b)) := by
  let F := G.long b 1
  let f := fun c ↦ L + F.indicator (fun _ ↦ (1:ℝ)) c
  have hp := right_mem_Icc.mpr G.ab.le
  have hf : (fun c ↦ G.wt G.b c * f c) =
      fun c ↦ G.term Set.univ G.b c * L + G.term F G.b c := by
    funext c
    by_cases hc : c ∈ F <;> simp [f,term,hc,mul_add]
  have hu := (G.sums hp (Set.univ : Set (Word ι 1))).mul_right L
  have hv := G.sums hp F
  refine (G.centre_sum (m:=m) (l:=l) hp E f (by rw [hf]; exact hu.add hv) ?_).trans ?_
  · intro c
    by_cases hc : c ∈ F
    · unfold f
      rw [indicator_of_mem hc]
      exact (G.cost_one h E c).trans (le_add_of_nonneg_left hL)
    unfold f
    rw [indicator_of_notMem hc,add_zero]
    exact he c (le_of_not_ge (by simpa [F,long] using hc))
  rw [hf,hu.tsum_add hv,tsum_mul_right]
  refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_left hL (h 1)) ?_)
    (sq_nonneg _)
  refine G.shift hp (left_mem_Icc.mpr G.ab.le) (Set.subset_univ F) ?_
  intro w hw
  exact mul_le_mul_of_nonpos_left (by simpa [F,long] using hw) (sub_nonpos.mpr G.ab.le)

end Gauge
end Pressure
end PMix.Fixed
