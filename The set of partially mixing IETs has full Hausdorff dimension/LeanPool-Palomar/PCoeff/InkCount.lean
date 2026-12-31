module

public import PCoeff.InkLevels

/-! # One-letter periods can only admit a two-letter alternative -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

namespace Ink
variable {F' : ℝ → ℝ} {n : ℕ} {y : Fin k → ℝ} {C D E : List (Fin k)}


def delta (U : List (Fin k)) (w : Fin k) := vector U - Pi.single w 1

theorem total (U : List (Fin k)) : ∑ i, vector U i = (U.length:ℝ) := by
  induction U with
  | nil => simp [vector]
  | cons i U ih =>
    rw [cons_vector,vector_one]
    simp [Finset.sum_add_distrib,ih,add_comm]

theorem charge (U : List (Fin k)) (w : Fin k) :
    ∑ i, delta U w i = (U.length:ℝ) - 1 := by
  simp [delta,Finset.sum_sub_distrib,total]

theorem count (hp : p.Valid) (hz : ∀ i, 0 < height p z i)
    (he : height p (delta U w) = 0) :
    U.length ≤ 2 ∧ (U.length = 2 →
      position p.top (delta U w) w = 1 ∧ ∀ i, position p.top (delta U w) i ∈ Icc 0 1) := by
  have hd (i) : 0 ≤ vector U i := counts_nn _ _
  obtain ⟨ha,hb,hc⟩ := levels hp he hz (w:=w)
    (fun j hj ↦ by simpa [delta,hj] using hd j) (by simp [delta]; linarith only [hd w])
  rw [charge] at hb
  refine ⟨by exact_mod_cast (show (U.length:ℝ) ≤ 2 by linarith),fun hn ↦ ?_⟩
  rw [hn] at hb
  have hm : position p.top (delta U w) w = 1 := by norm_num at hb; linarith
  rw [hm,sub_self] at hc
  exact ⟨hm,hc⟩

end Ink

end Hinge

end Prism
end PMix.Fixed
