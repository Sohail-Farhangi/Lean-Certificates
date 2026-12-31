module

public import PCoeff.TraverseStarts
public import PCoeff.EdgePeel

/-! # Class recognition from any sufficiently long word -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}


def Accept (p : Rows (Fin k)) (f : Fin k → ℝ) (A : List (Fin k)) :=
  ∃ V W, A = V ++ W ∧ V ≠ [] ∧ height p (vector V - f) = 0

theorem cut_word (h : follows p x (A++B) a b) :
    ∃ c, follows p x A a c ∧ follows p x B c b := by
  induction A generalizing a with
  | nil => exact ⟨a,rfl,h⟩
  | cons i A ih =>
    rw [List.cons_append,follows] at h
    obtain ⟨c,hc,ht⟩ := ih h.2
    exact ⟨c,by rw [follows]; exact ⟨h.1,hc⟩,ht⟩

theorem recognize (hp : p.Valid) (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < height p z i)
    (h : follows p x A a b) (ht : height p z ⬝ᵥ f < cost (height p z) A) :
    a ∈ works p x f ↔ Accept p f A := by
  constructor
  · rintro ⟨c,V,hn,hV,hf⟩
    have hl : V.length ≤ A.length := by
      by_contra! hh
      obtain ⟨W,rfl,_⟩ := follow_prefix hp hx h hV hh.le
      rw [← roof_eq hp hf] at ht
      exact ht.not_ge (show cost (height p z) A ≤ cost (height p z) (A++W) by
        rw [cost_add]; exact le_add_of_nonneg_right (cost_nn hz W))
    obtain ⟨W,he,_⟩ := follow_prefix hp hx hV h hl
    exact ⟨V,W,he,hn,hf⟩
  rintro ⟨V,W,rfl,hn,hf⟩
  obtain ⟨c,hc,_⟩ := cut_word h
  exact ⟨c,V,hn,hc,hf⟩

end Traverse
end PMix.Fixed
