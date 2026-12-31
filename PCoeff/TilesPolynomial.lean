module

public import PCoeff.TilesCell
public import PCoeff.TilesJoint

/-! # Exact polynomial score for each displacement sign -/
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

def criterion (p : Rows (Fin k)) (f : Fin k → ℝ) (l : List (Arrow (Fin k)))
    (neg : Prop) (i j i' j' : Fin k) (n : ℕ) :=
  paint p f neg (path l i' j' n) i j

def pieces (p : Rows (Fin k)) (f : Fin k → ℝ) (l : List (Arrow (Fin k)))
    (neg : Prop) (i j w : Fin k) (x : Fin k → ℝ) :=
  ∑ o, ∑ v, (number l (criterion p f l neg i j) o v : ℝ) * edgeWidth w x o v

theorem share_exact (h : Walk p l r) (hp : p.Valid) (hw : Widths l y (a • x))
    (hs : s = p.jump y ⬝ᵥ f) (hy : Normalized y) (hf : Rapid p r l f)
    (H : Wide r w (a • x) d) (i j : Fin k) :
    volume.real (shade p y f s i j) = a * pieces p f l (s ≤ 0) i j w x := by
  have he := color_vol hp hy.1 hs i j
  have ho : ByCell p r l y (a • x) (colored p y f s i j)
      (criterion p f l (s ≤ 0) i j) := by
    intro i' j' n t hn ht
    exact read_color h hp hw hs hf hn ht
  rw [← he.2,full_count (G:=colored p y f s i j) h hp hw hy (fun _ hh ↦ hh.1) he.1 ho]
  simp only [pieces,H.price,edge_smul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm ..

def points (p : Rows (Fin k)) (f : Fin k → ℝ) (l : List (Arrow (Fin k))) (neg : Prop)
    (w : Fin k) (x z : Fin k → ℝ) :=
  ∑ i, ∑ j, rate p z i j * pieces p f l neg i j w x

theorem score_exact (h : Walk p l r) (hp : p.Valid) (hw : Widths l y (a • x))
    (hs : s = p.jump y ⬝ᵥ f) (hy : Normalized y) (hf : Rapid p r l f)
    (H : Wide r w (a • x) d) (z : Fin k → ℝ) :
    value p y z f s = a * points p f l (s ≤ 0) w x z := by
  rw [shade_value hp hy.1]
  simp only [points,share_exact h hp hw hs hy hf H,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm ..

end Tiles

end Traverse
end PMix.Fixed
