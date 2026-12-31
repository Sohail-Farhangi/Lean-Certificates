module

public import PCoeff.TraverseReturn
public import PCoeff.TraverseShift

/-! # A successful transition persists over the full long-label region -/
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


def Alive (p : Rows (Fin k)) (l : List (Arrow (Fin k))) (w : Fin k)
    (f : Fin k → ℝ) :=
  ∃ i j n, n < (itinerary l i).length ∧ (i=w ∨ j=w) ∧ Accept p f (path l i j n)

theorem live (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x)
    (H : Wide r w x d) (hf : Rapid p r l f) (ha : (works p y f).Nonempty) :
    Alive p l w f := by
  obtain ⟨a,b,hb⟩ := ha
  obtain ⟨i,n,hn,t,ht,rfl⟩ := h.reach hp hw (start_end hp hw.positive hb).1
  have hr := h.valid hp
  obtain ⟨j,hj⟩ := hr.top_cover (hr.iet_mem H.pos ht)
  have hc : t ∈ cross r x i j := ⟨ht,hj⟩
  obtain ⟨z,hz,hz'⟩ := hf
  exact ⟨i,j,n,hn,via_rail H.rail H.pos H.space hc,
    (at_floor h hp hw hz (hz' _) hn hc).mp ⟨b,hb⟩⟩

theorem revive (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x)
    (H : Wide r w x d) (hf : Rapid p r l f) (ha : Alive p l w f) :
    (works p y f).Nonempty := by
  obtain ⟨i,j,n,hn,he,ha⟩ := ha
  have hc : (cross r x i j).Nonempty := by
    by_contra! hh
    have hd := H.bound he
    rw [hh,measureReal_empty] at hd
    exact H.fee.not_ge hd
  obtain ⟨a,h₁⟩ := hc
  obtain ⟨z,hz,hz'⟩ := hf
  exact ⟨_,(at_floor h hp hw hz (hz' _) hn h₁).mpr ha⟩

end Traverse
end PMix.Fixed
