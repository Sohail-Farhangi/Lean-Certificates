module

public import PCoeff.Bounds
public import PCoeff.Cuts

/-! # Fixed levels on a collection of orders -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}

abbrev Orders (k : ℕ) := Set (Equiv.Perm (Fin k))

def inClass (R : Orders k) (g : Bool) (F : Property) : ℝ≥0∞ :=
  ⨆ π ∈ R, dimH (lengths π g F)

theorem all_orders (k : ℕ) (g : Bool) (F : Property) :
    inClass (Set.univ : Orders k) g F = dimension k g F := by
  simp [inClass,dimension_eq]

variable {R : Orders k} {F H : Property}

theorem order_le (hπ : π ∈ R) : dimH (lengths π g F) ≤ inClass R g F :=
  le_iSup₂_of_le π hπ le_rfl

theorem class_le : inClass R g F ≤ dimension k g F := by
  rw [inClass,dimension_eq]
  exact iSup₂_le fun π _ ↦ le_iSup (fun p ↦ dimH (lengths p g F)) π

theorem class_mono (h : ∀ T, F T → H T) : inClass R g F ≤ inClass R g H := by
  apply iSup₂_le
  intro π hπ
  exact (dimH_mono (s := lengths π g F) (t := lengths π g H) fun _ hx ↦ ⟨hx.1,hx.2.1,h _ hx.2.2⟩).trans
    (order_le hπ)

theorem class_flag (R : Orders k) (F : Property) (g : Bool) :
    inClass R true F ≤ inClass R g F := by
  apply iSup₂_le
  intro π hπ
  exact (dimH_mono (s := lengths π true F) (t := lengths π g F) fun _ hx ↦ ⟨hx.1,fun _ ↦ hx.2.1 rfl,hx.2.2⟩).trans
    (order_le hπ)

theorem class_bound (R : Orders k) (g : Bool) (F : Property) (hk : 1 ≤ k) :
    (inClass R g F).toReal ≤ ambient k := by
  have h := ENNReal.toReal_mono (ENNReal.natCast_ne_top (k-1))
    (class_le.trans (dimension_le k hk g F) : inClass R g F ≤ _)
  simpa only [ambient,ENNReal.toReal_natCast] using h

end PMix.Fixed
