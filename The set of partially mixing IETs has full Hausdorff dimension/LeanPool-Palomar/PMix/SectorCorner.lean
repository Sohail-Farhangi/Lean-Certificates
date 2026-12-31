module

public import PMix.SectorBox
public import PMix.SectorSwitch
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Basic.Real.Basic

/-! # A countable set of boxes separates all points of a real corner -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set

abbrev Corner (r : ℝ) := Ico (0:ℝ) r × Ico (0:ℝ) r
variable {L : Subfield ℝ} {r : L}

abbrev Boxes (r : L) := Ioc (0 : L) r × Ioc (0 : L) r

def covers (a : Boxes r) (x : Corner r) : Prop :=
  x.1.val < (a.1.val : ℝ) ∧ x.2.val < (a.2.val : ℝ)

def big (hr : 0 < r) : Boxes r := (⟨r,hr,le_rfl⟩,⟨r,hr,le_rfl⟩)

theorem big_covers (hr : 0 < r) (x : Corner r) : covers (big hr) x :=
  ⟨x.1.property.2,x.2.property.2⟩

theorem split_axis {x y : Ico 0 (r:ℝ)} (h : x.val < y.val) :
    ∃ a : Ioc (0 : L) r, x.val < (a.val : ℝ) ∧ (a.val : ℝ) < y.val := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
  exact ⟨⟨⟨q,SubfieldClass.ratCast_mem L q⟩,x.property.1.trans_lt hq,(hq'.trans y.property.2).le⟩,hq,hq'⟩

theorem split_box (hr : 0 < r) (x y : Corner r) (h : x ≠ y) :
    ∃ t : Boxes r, (covers t x ∧ ¬covers t y) ∨ (¬covers t x ∧ covers t y) := by
  let b : Ioc (0 : L) r := ⟨r,hr,le_rfl⟩
  rcases lt_trichotomy x.1.val y.1.val with ha|ha|ha
  · obtain ⟨a,hx,hy⟩ := split_axis ha
    exact ⟨(a,b),.inl ⟨⟨hx,x.2.property.2⟩,fun hy' ↦ hy.not_ge hy'.1.le⟩⟩
  · rcases lt_trichotomy x.2.val y.2.val with hb|hb|hb
    · obtain ⟨a,hx,hy⟩ := split_axis hb
      exact ⟨(b,a),.inl ⟨⟨x.1.property.2,hx⟩,fun hy' ↦ hy.not_ge hy'.2.le⟩⟩
    · exact False.elim (h (Prod.ext (Subtype.ext ha) (Subtype.ext hb)))
    obtain ⟨a,hy,hx⟩ := split_axis hb
    exact ⟨(b,a),.inr ⟨fun hx' ↦ hx.not_ge hx'.2.le,⟨y.1.property.2,hy⟩⟩⟩
  obtain ⟨a,hy,hx⟩ := split_axis ha
  exact ⟨(a,b),.inr ⟨fun hx' ↦ hx.not_ge hx'.1.le,⟨hy,y.2.property.2⟩⟩⟩

end PMix.Sectors
