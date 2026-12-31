module

public import PCoeff.DockNext
public import PCoeff.DockLong

/-! # The next later split sees the present position in its preceding gap -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Dock
open PMix.Rauzy Return PMix.Marker Suspend Radial Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {A J l v t b : List (Arrow (Fin k))} {x y z : Space k}
  {g : Gaps r A J} {F G : Set (Space k × Space k)}


theorem Earliest.fits (C : Return.Cut r A J) (hr : r.Valid) (hp : p.Valid)
    (hz : z ∈ interior (Suspend.cone p)) (h : Earliest r A J p x z v)
    (ha : undo v z ∈ past r (A++Rauzy.segment A J g.val)) :
    v.length ≤ (Rauzy.segment A J g.val).length := by
  let _ := C.ne
  have hw := segment_walk C.left C.right g.property.1
  by_contra! hn
  obtain ⟨t,he,ht⟩ := suffix hw h.walk hr hp (past_last C.left hr ha)
    (past_now h.walk hz) hn.le
  have hl := span_pos C g
  have hx := h.front
  rw [he,List.append_assoc,raw_append] at hx
  obtain ⟨y,hy,hy'⟩ := hx
  have ht' : Next r A J p x z t := by
    refine ⟨ht,List.length_pos_iff.mp ?_,?_,?_⟩
    · rw [he,List.length_append] at hn
      omega
    · rw [raw_append]
      exact ⟨_,segment_start C g hy,hy'⟩
    rw [he,undo_append ht hw] at ha
    exact (past_join hw _).mp ha
  have hh := h.first t ht'
  rw [he,List.length_append] at hh
  omega

theorem Earliest.port (C : Return.Cut r A J) (hr : r.Valid) (hp : p.Valid)
    (hz : z ∈ interior (Suspend.cone p)) (h : Earliest r A J p x z v)
    (ha : undo v z ∈ past r (A++Rauzy.segment A J g.val)) :
    ∃ d : Port r A J p, (x,z) ∈ d.cell := by
  let _ := C.ne
  have hw := segment_walk C.left C.right g.property.1
  obtain ⟨t,he,ht⟩ := suffix h.walk hw hp hr (past_now h.walk hz)
    (past_last C.left hr ha) (h.fits C hr hp hz ha)
  rw [he,← List.append_assoc] at ha
  exact ⟨⟨t,v,g,ht,h.walk,he.symm,h.live⟩,h.front,(past_join h.walk _).mp ha⟩

end Dock
end PMix.Fixed
