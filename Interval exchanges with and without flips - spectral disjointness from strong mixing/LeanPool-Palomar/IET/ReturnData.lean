module
public import IET.ReturnHeavy

/-! # Normalized coordinates on the finite return partition -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Return
noncomputable section
open Compress

variable {T : ℝ → ℝ} {l r : ℝ}

namespace Family
variable (D : Family T l r)

theorem cell_sum (h₁ : 0 ≤ l) (h₂ : r ≤ 1) (h₃ : l < r) :
    ∑ p ∈ D.pieces, (p.2-p.1) = r-l := by
  have := uniform_prob
  have hs : Ioo l r ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo h₁ h₂
  have he : (⋃ p ∈ D.pieces, cell p) =ᵐ[uniform] Ioo l r := by
    filter_upwards [D.cover] with x hx
    apply propext
    constructor
    · intro hy
      obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp hy
      exact D.subset p hp hxp
    intro h
    obtain ⟨p,hp,hxp⟩ := hx h
    exact mem_iUnion₂.mpr ⟨p,hp,hxp⟩
  calc
    _ = ∑ p ∈ D.pieces, uniform.real (cell p) :=
      Finset.sum_congr rfl fun p hp =>
        (cell_length (D.pos p hp) ((D.subset p hp).trans hs)).symm
    _ = uniform.real (⋃ p ∈ D.pieces, cell p) :=
      (measureReal_biUnion_finset D.disjoint (fun _ _ => measurableSet_Ioo)).symm
    _ = uniform.real (Ioo l r) := congrArg ENNReal.toReal (measure_congr he)
    _ = _ := cell_length (p := (l,r)) h₃ hs

theorem area_le (ht : MeasurePreserving T uniform uniform) (h₁ : 0 ≤ l) (h₂ : r ≤ 1)
    {p : ℝ × ℝ} (hp : p ∈ D.pieces) : D.height p * (p.2-p.1) ≤ (1:ℝ) := by
  have := uniform_prob
  rw [← cell_length (D.pos p hp) ((D.subset p hp).trans (Ioo_subset_Ioo h₁ h₂))]
  apply (Finset.single_le_sum (f := fun q => (D.height q : ℝ) * uniform.real (cell q))
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) hp).trans
  rw [← D.total_area ht]
  exact measureReal_le_one

def delta (p : ℝ × ℝ) : ℝ := T^[D.height p] ((p.1+p.2)/2) - (p.1+p.2)/2

theorem shift {p : ℝ × ℝ} (hp : p ∈ D.pieces) {x : ℝ} (hx : x ∈ cell p) :
    T^[D.height p] x = x + D.delta p := by
  obtain ⟨d,hd⟩ := D.level p hp _ le_rfl
  have he := D.pos p hp
  unfold delta
  rw [hd x hx,hd _ (show (p.1+p.2)/2 ∈ cell p from ⟨by linarith,by linarith⟩)]
  ring

def imageCell (p : ℝ × ℝ) := Ioo (p.1 + D.delta p) (p.2 + D.delta p)

theorem mem_imageCell {p : ℝ × ℝ} (hp : p ∈ D.pieces) {z : ℝ} :
    z ∈ D.imageCell p ↔ ∃ x ∈ cell p, T^[D.height p] x = z := by
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨z-D.delta p, ⟨by linarith,by linarith⟩, ?_⟩
    rw [D.shift hp ⟨by linarith,by linarith⟩, sub_add_cancel]
  · rintro ⟨x,hx,rfl⟩
    rw [D.shift hp hx]
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem imageCell_bounds {p : ℝ × ℝ} (hp : p ∈ D.pieces) :
    l ≤ p.1 + D.delta p ∧ p.2 + D.delta p ≤ r := by
  apply (Ioo_subset_Ioo_iff (add_lt_add_left (D.pos p hp) (D.delta p))).mp
  intro z hz
  obtain ⟨x,hx,rfl⟩ := (D.mem_imageCell hp).mp hz
  exact (D.first p hp x hx).hit

theorem imageCell_disjoint (h : IntervalModel 0 1 uniform T) :
    (D.pieces : Set (ℝ × ℝ)).PairwiseDisjoint D.imageCell := by
  intro p hp q hq hne
  apply disjoint_left.mpr
  intro z hz hw
  obtain ⟨x,hx,he⟩ := (D.mem_imageCell hp).mp hz
  obtain ⟨y,hy,he'⟩ := (D.mem_imageCell hq).mp hw
  have h₁ := D.first p hp x hx
  have h₂ := D.first q hq y hy
  have e := backwards h h₁.toPrefix h₂.toPrefix (he.trans he'.symm)
    (iff_of_false h₁.pos.ne' h₂.pos.ne')
  exact disjoint_left.mp (D.disjoint hp hq hne) hx (e.1.symm ▸ hy)

end Family
end
end IET.Return
