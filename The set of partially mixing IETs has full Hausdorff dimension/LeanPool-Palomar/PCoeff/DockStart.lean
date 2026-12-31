module

public import PCoeff.DockPort
public import PCoeff.DockMarker

/-! # An intermediate chart determines the previous occurrence -/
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


namespace Port
variable {d c : Port r A J p}

theorem start_eq (C : Return.Cut r A J) (hc : Clean (A++J)) (hr : r.Valid)
    (hd : (x,z) ∈ d.cell) (he : (x,z) ∈ c.cell)
    (hn : d.start.length ≤ c.start.length) : c.start = d.start := by
  let _ := C.ne
  obtain ⟨t,ht,hw⟩ := Suspend.suffix (C.left.append d.left) (C.left.append c.left)
    hr hr hd.2 he.2 (by simpa using hn)
  have hX := d.origin hd.1
  have hJ := Walk.raw_prefix ((d.gap.property.1.append C.left).append C.right)
    (show product ℝ d.start *ᵥ x ∈ raw (J ++ (d.gap.val++A++J)) by
      simpa only [marked,Rauzy.segment,List.append_assoc] using hX)
  have hy : product ℝ d.start *ᵥ x ∈ raw (d.start ++ (c.rest ++ J)) :=
    by rw [raw_append]; exact ⟨_,he.1,rfl⟩
  obtain ⟨b,hb,_⟩ := C.right.raw_rest (d.left.append (c.right.append C.right))
    hJ hy (by simp only [List.length_append]; omega)
  have hs : A ++ marked A J c.gap.val = t ++ (A++J) ++ b := by
    rw [marked,← c.complete,← List.append_assoc,← List.append_assoc,ht]
    simp only [List.append_assoc] at hb ⊢
    rw [hb]
  have hl : t.length < (Rauzy.segment A J c.gap.val).length := by
    have ha := congrArg List.length ht
    have hc' := List.length_pos_iff.mpr c.unfinished
    rw [← c.complete,List.length_append]
    simp only [List.length_append] at ha
    omega
  rw [no_early C hc hw hs hl,List.nil_append] at ht
  exact List.append_cancel_left ht

end Port

end Dock
end PMix.Fixed
