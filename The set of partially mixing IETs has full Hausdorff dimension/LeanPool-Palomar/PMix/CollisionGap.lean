module

public import PMix.CollisionDisplace

/-! # A finite-scale lower bound for disagreement on the joining -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Pair}


open PMix.Variation PMix.Isolation

variable {E : Set C.Points} {L k : ℝ} {p q : C.Pair}

theorem force_gap [IsProbabilityMeasure ν] [Countable K] [IsProbabilityMeasure C.area]
    {a b r : ℝ} (M : Net a)
    (hL : 0 < L) (hl : ∀ i, 16*L ≤ B.r i) (hk : 0 < k) (ha : 2*a ≤ L)
    (hb : ∀ i, B.r i ≤ 1) (hr : b ≤ r)
    (hf : ν.map Prod.fst = C.area) (hs : ν.map Prod.snd = C.area)
    (hv : ∀ t, MeasurePreserving (C.V.together.move t) ν ν)
    (hc : Isolation.mass ν C.dy r < M.quota n * M.quota n)
    (hm : MeasurableSet E) (he : C.Layer E) (hd : C.Displaced E L a k b) :
    k/4 < ν.real (C.clash E) * (2*L) := by
  by_contra! hn
  have hu := C.safe_mass hL hl hk hf hs hv hm hn
  obtain ⟨x,hx,y,hy,ht,hdiff⟩ := C.near_two M hb hc hu
  exact hdiff.not_ge ((C.force_close he hx hy ha ht hd).trans hr)

end PMix.Sectors.Board.Rows
