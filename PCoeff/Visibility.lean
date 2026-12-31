module

public import PCoeff.CeilingBonus
public import PMix.Bonus

/-! # The event of a marker before the height cutoff -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Speed
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k N : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {W l : List (Arrow (Fin k))} {x y : Fin k → ℝ} {M D K B m : ℝ}


def final (l : List (Arrow (Fin k))) (x : Fin k → ℝ) := x ᵥ* product ℝ l

theorem final_nil (x : Fin k → ℝ) : final [] x = x := by simp [final,product]
theorem final_append (x : Fin k → ℝ) (l w : List (Arrow (Fin k))) :
    final (l++w) x = final w (final l x) := by rw [final,product_append,← vecMul_vecMul]; rfl
theorem final_cons (x : Fin k → ℝ) (l : List (Arrow (Fin k))) (e : Arrow (Fin k)) :
    final (e::l) x = final l (gain e.winner e.loser x) := by
  rw [show e::l = [e]++l by rfl,final_append]
  simp [final,product,gain_matrix]

theorem final_bound (hK : 0 ≤ K) (hx : ∀ i, x i ≤ K) (l : List (Arrow (Fin k))) :
    ∀ i, final l x i ≤ 2^l.length * K := by
  induction l generalizing x K with
  | nil => simpa only [final_nil,List.length_nil,pow_zero,one_mul] using hx
  | cons e l ih =>
    intro i
    rw [final_cons,List.length_cons,pow_succ,mul_assoc]
    exact ih (by positivity) (gain_bound hx _ _ · hK) i

def visible (r : Rows (Fin k)) (W : List (Arrow (Fin k))) (B : ℝ)
    (p : Rows (Fin k)) (x : Fin k → ℝ) :=
  {z | ∃ l, Walk p l r ∧ z ∈ raw (l++W) ∧ ∀ i, final (l++W) x i ≤ B}

theorem into_visible (he : Step p e q) :
    Pulls e (visible r W B q (gain e.winner e.loser x)) (visible r W B p x) := by
  rintro z ⟨l,hl,hz,h⟩ _
  refine ⟨_,.cons he hl,?_,?_⟩
  · rw [List.cons_append,raw_cons]
    exact mem_image_of_mem _ hz
  rwa [List.cons_append,final_cons]

theorem or_into (he : Step p e q) :
    Pulls e (visible r W B q (gain e.winner e.loser x) ∪ raw l)
      (visible r W B p x ∪ raw (e::l)) := by
  rintro z (hz|hz) hp
  · exact Or.inl (into_visible he _ hz hp)
  · rw [raw_cons]
    exact Or.inr (mem_image_of_mem _ hz)

end Speed

end PMix.Fixed
