module

public import PCoeff.TilesPaint

/-! # Short marks select a label pair on a two-tower itinerary -/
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

theorem some_paint (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hz : ∀ i, 0 < height p z i)
    (ha : follows p x (o :: A) a b)
    (ht : height p z ⬝ᵥ f < cost (height p z) A)
    (hh : p.iet x a ∈ works p x f) (neg : Prop) :
    ∃ i j, paint p f neg (o :: A) i j := by
  rw [follows] at ha
  obtain ⟨V,W,rfl,hv,he⟩ := (recognize hp hx hz ha.2 ht).mp hh
  have hw : W ≠ [] := by
    intro ew
    rw [ew,List.append_nil,← roof_eq hp he] at ht
    exact lt_irrefl _ ht
  by_cases hn : neg
  · obtain ⟨j,U,rfl⟩ := List.exists_cons_of_ne_nil hv
    exact ⟨o,j,o,j::U,W,rfl,hv,he,by rw [ite_eq_left hn]; exact ⟨rfl,U,rfl⟩⟩
  obtain ⟨j,U,rfl⟩ := List.exists_cons_of_ne_nil hw
  have he' : ∃ B i, V = B ++ [i] := by
    induction V using List.reverseRecOn with
    | nil => contradiction
    | append_singleton V i _ => exact ⟨V,i,rfl⟩
  obtain ⟨B,i,rfl⟩ := he'
  exact ⟨i,j,o,B++[i],j::U,rfl,hv,he,by rw [ite_eq_right hn]; exact ⟨⟨B,rfl⟩,U,rfl⟩⟩

end Tiles

end Traverse
end PMix.Fixed
