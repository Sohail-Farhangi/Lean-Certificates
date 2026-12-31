module

public import PCoeff.TraverseWide
public import PCoeff.TraverseSum

/-! # Comparing one defective floor between two realizations -/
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


theorem width_cost (hx : ∀ i, 0 < x i) (p r : Rows (Fin k))
    (y f : Fin k → ℝ) (i : Fin k) (n : ℕ) :
    volume.real (bad p r y x f i n) ≤ x i :=
  (measureReal_mono (bad_sub p r y x f i n) (by simp [piece])).trans_eq (part_length _ hx i)

def Rapid (p r : Rows (Fin k)) (l : List (Arrow (Fin k))) (f : Fin k → ℝ) :=
  ∃ z, (∀ i, 0 < height p z i) ∧ ∀ j, height p z ⬝ᵥ f < height r (undo l z) j

theorem bad_large {x' y' : Fin k → ℝ} {d' : ℝ}
    (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x) (hw' : Widths l y' x')
    (H : Wide r w x d) (H' : Wide r w x' d') (hf : Rapid p r l f)
    (hn : n < (itinerary l i).length)
    (ha : (bad p r y' x' f i n).Nonempty) :
    d ≤ volume.real (bad p r y x f i n) := by
  obtain ⟨a,ha,hb⟩ := ha
  have hr := h.valid hp
  obtain ⟨j,hj⟩ := hr.top_cover (hr.iet_mem H'.pos ha)
  have hc : a ∈ cross r x' i j := ⟨ha,hj⟩
  obtain ⟨z,hz,ht⟩ := hf
  have he : ¬Accept p f (path l i j n) := fun hh ↦ hb.2
    ((at_floor h hp hw' hz (ht _) hn hc).mpr hh)
  have hs : cross r x i j ⊆ bad p r y x f i n := by
    intro t ht'
    refine ⟨ht'.1,h.level_base hp hw i n ⟨t,ht'.1,rfl⟩,?_⟩
    exact fun hu ↦ he ((at_floor h hp hw hz (ht _) hn ht').mp hu)
  exact (H.bound (via_rail H'.rail H'.pos H'.space hc)).trans
    (measureReal_mono hs (measure_ne_top_of_subset (bad_sub ..) (by simp [piece])))

end Traverse
end PMix.Fixed
