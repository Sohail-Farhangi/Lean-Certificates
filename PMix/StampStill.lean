module

public import PMix.StampRank
public import PMix.StampClimb

/-! # The horizontal coordinate is fixed until the roof is reached -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

namespace Stage
variable (V : Stage x h σ) {p q : Plane} {i : Fin (n+2)} {m : ℕ}

variable {a b : ℕ} {y : ℝ}


theorem still_x (hx : Normalized x) (ha : a < (itinerary V.word i).length)
    (hb : m+a < (itinerary V.word i).length) (hp : p.1 ∈ V.floorSet i a)
    (hy : p.2 ∈ Ico (0:ℝ) 1) :
    (V.scan (toss x m p)).1 = (V.scan p).1 := by
  obtain ⟨r,z⟩ := p
  obtain ⟨s,hs,ht⟩ := hp
  change ((evenRows n).iet x)^[a] s = r at ht
  rw [even_iet] at ht
  subst r
  have he : toss x m (climb x a s,z) = (climb x (m+a) s,z) :=
    Prod.ext (Function.iterate_add_apply _ _ _ _).symm rfl
  change (V.scan (toss x m (climb x a s,z))).1 = (V.scan (climb x a s,z)).1
  rw [he]
  simp only [scan,Function.comp_apply,V.unflat_floor hx hs ha hy,V.unflat_floor hx hs hb hy,
    planeStretch,Prod.map_apply]

end Stage
end PMix.Reversal
