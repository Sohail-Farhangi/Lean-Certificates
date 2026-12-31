module

public import PCoeff.TilesChoose

/-! # Transition criterion for a selected endpoint -/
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

def colored (p : Rows (Fin k)) (x f : Fin k → ℝ) (s : ℝ) (i j : Fin k) : Set ℝ :=
  {a | a ∈ base x ∧ p.iet x a ∈ works p x f ∧
    p.iet x a + max s 0 ∈ piece p.bottom x i ∩ piece p.top x j}

theorem read_color {i' j' : Fin k} (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x)
    (hs : s = p.jump y ⬝ᵥ f) (hf : Rapid p r l f) (hn : n < (itinerary l i).length)
    (ha : a ∈ cross r x i j) :
    (p.iet y)^[n] a ∈ colored p y f s i' j' ↔ paint p f (s ≤ 0) (path l i j n) i' j' := by
  have hh := read_path h hp hw hn ha
  have hy := hw.positive
  refine ⟨?_,fun ht ↦ ⟨h.level_base hp hw i n ⟨a,ha.1,rfl⟩,read_paint hp hy hs hh ht⟩⟩
  rintro ⟨_,hwk,hd,hu⟩
  obtain ⟨z,hz,ht⟩ := hf
  have hn' : (itinerary l i).drop n ≠ [] := by
    intro he
    have hh' := congrArg List.length he
    rw [List.length_drop,List.length_nil] at hh'
    omega
  obtain ⟨o,A,he⟩ := List.exists_cons_of_ne_nil hn'
  have hc : height p z ⬝ᵥ f < cost (height p z) (A++itinerary l j) := by
    rw [cost_add,cost_label h hp]
    exact (ht _).trans_le (le_add_of_nonneg_left (cost_nn hz _))
  rw [path,he,List.cons_append] at hh ⊢
  obtain ⟨i₀,j₀,h₀⟩ := some_paint hp hy hz hh hc hwk (s ≤ 0)
  obtain ⟨_,hi,hj⟩ := read_paint hp hy hs hh h₀
  have h₁ := piece_unique hy hi hd (hp.2.2 i₀).2 (hp.2.2 i').2
  have h₂ := piece_unique hy hj hu (hp.2.2 j₀).1 (hp.2.2 j').1
  rwa [← h₁,← h₂]

end Tiles

end Traverse
end PMix.Fixed
