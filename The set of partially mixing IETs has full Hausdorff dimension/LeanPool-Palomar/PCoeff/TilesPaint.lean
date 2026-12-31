module

public import PCoeff.TraverseReturn

/-! # Reading both labels adjacent to the selected endpoint -/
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

namespace Tiles

def paint (p : Rows (Fin k)) (f : Fin k → ℝ) (neg : Prop) (A : List (Fin k))
    (i j : Fin k) : Prop :=
  ∃ o V W, A = o :: (V ++ W) ∧ V ≠ [] ∧ height p (vector V - f) = 0 ∧
    if neg then o = i ∧ ∃ U, V = j :: U else (∃ U, V = U ++ [i]) ∧ ∃ U, W = j :: U

theorem label_last (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (h : follows p x (A++[i]) a b) : b ∈ piece p.bottom x i := by
  obtain ⟨c,_,hh⟩ := cut_word h
  rw [follows,follows] at hh
  exact hh.2 ▸ arrives hp hx hh.1

theorem read_paint (hp : p.Valid) (hx : ∀ i, 0 < x i) (hs : s = p.jump x ⬝ᵥ f)
    (h : follows p x A a b) (hh : paint p f (s ≤ 0) A i j) :
    p.iet x a ∈ works p x f ∧
    p.iet x a + max s 0 ∈ piece p.bottom x i ∩ piece p.top x j := by
  obtain ⟨o,V,W,rfl,hv,he,ha⟩ := hh
  rw [follows] at h
  obtain ⟨c,hc,hd⟩ := cut_word h.2
  have hm : Match p x f (p.iet x a) c := ⟨V,hv,hc,he⟩
  refine ⟨⟨c,hm⟩,?_⟩
  split at ha
  next hy =>
    obtain ⟨rfl,U,rfl⟩ := ha
    rw [max_eq_right hy,add_zero]
    rw [follows] at hc
    exact ⟨arrives hp hx h.1,hc.1⟩
  next hy =>
    obtain ⟨⟨U,rfl⟩,V,rfl⟩ := ha
    rw [max_eq_left (le_of_not_ge hy),hs,← (start_end hp hx hm).2.2]
    rw [follows] at hd
    exact ⟨label_last hp hx hc,hd.1⟩

end Tiles

end Traverse
end PMix.Fixed
