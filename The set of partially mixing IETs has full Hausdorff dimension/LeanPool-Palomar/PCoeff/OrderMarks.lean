module

public import PCoeff.OrderTwo
public import PCoeff.OrderTwin

/-! # A pair of distinguished seams in each nonflat standard order -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}

open Matrix Finset
open scoped Matrix
variable {j : Fin k} {v : List (Arrow (Fin k))}

open PMix.Fixed.Edge Suspend


structure Marks (p : Rows (Fin k)) where
  a : Fin k
  b : Fin k
  A : List (Fin k)
  B : List (Fin k)
  axis : Axis p a b A B
  l : Fin k
  r : Fin k
  i : Fin k
  j : Fin k
  hl : l ∈ A
  hr : r ∈ A
  order : ∀ x : Fin k → ℝ, (∀ u, 0 < x u) → position p.top x l < position p.top x r
  rear : ∀ x : Fin k → ℝ, (∀ u, 0 < x u) → BackBreak p x i l
  fore : ∀ x : Fin k → ℝ, (∀ u, 0 < x u) → Break p x j r

theorem marked (hs : Standard p) (hf : ¬Flat p) : Nonempty (Marks p) := by
  obtain ⟨hp,a,b,U,V,hn,ht,hb⟩ := hs
  have h : Axis p a b U V := ⟨hp,hn,ht,hb⟩
  have he : U ≠ V := by
    intro e
    subst V
    exact hf ⟨a,b,U,h⟩
  have hh := hp.1
  rw [ht] at hh
  obtain ⟨l,hl,r,hr,h₁,h₂,h₃⟩ :=
    two_kinks (List.nodup_append'.mp (List.nodup_cons.mp hh).2).1 h.perm he
  obtain ⟨i,hi⟩ := h.rear hl h₁
  obtain ⟨j,hj⟩ := h.fore hr h₂
  refine ⟨⟨a,b,U,V,h,l,r,i,j,hl,hr,?_,hi,hj⟩⟩
  intro x hx
  rw [(h.positions hl x).1,(h.positions hr x).1]
  exact add_lt_add_right (h₃ x hx) _

end Order

end PMix.Fixed
