module

public import PCoeff.FabricGates
public import PCoeff.FabricToken
public import PMix.TileIndependent
public import PMix.TileCaptured
public import PMix.TileCombine
public import PMix.TileClose

/-! # Flat sections, layer independence and phase concentration -/
@[expose] public section
noncomputable section

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {n : ℕ} (C : Sheet (n+1)) {ν : Measure C.Points}

open PMix.Twist PMix.Variation PMix.Zip Period
open scoped Classical Matrix
variable {z w : Book (n+1)} {p : C.Points} {s t : ℝ}


variable [IsProbabilityMeasure C.area] {E F Z : Set C.Points}

theorem flat_product (h : C.Flat E) (he : MeasurableSet E)
    (hl : C.Layer F) (hf : MeasurableSet F) (i : Fin (n+1)) :
    C.area.real (C.tile i ∩ F) * C.area.real (C.tile i ∩ E) =
      C.area.real (C.tile i) * C.area.real ((C.tile i ∩ F) ∩ E) := by
  have ha := C.flat_height h he i (S:=C.band F i) inter_subset_left (C.band_meas hf i)
  have hb := C.uniform_height C.v_area i (S:=C.band F i)
    inter_subset_left (C.band_meas hf i)
  rw [C.band_eq hl] at ha hb
  apply mul_left_cancel₀ (C.room.pos.trans_le (C.large i)).ne'
  rw [← mul_assoc,← hb, mul_left_comm (C.r i), ← ha]
  ring

theorem layer_error {G : Set C.Points} (h : C.Flat E) (he : MeasurableSet E)
    (hl : C.Layer F) (hf : MeasurableSet F) (i : Fin (n+1))
    (hg : G ⊆ F ∪ Z) (hz : F ∩ E ⊆ Z) :
    C.area.real (C.tile i ∩ G) * C.area.real (C.tile i ∩ E) ≤ 2*C.area.real Z := by
  have ha : C.tile i ∩ G ⊆ (C.tile i ∩ F) ∪ Z :=
    fun _ a ↦ (hg a.2).imp (And.intro a.1) id
  have hb : (C.tile i ∩ F) ∩ E ⊆ Z := fun _ a ↦ hz ⟨a.1.2,a.2⟩
  have hu (V : Set C.Points) : C.area.real V ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  refine (mul_le_mul_of_nonneg_right ((measureReal_mono ha).trans
    (measureReal_union_le _ _)) measureReal_nonneg).trans ?_
  rw [add_mul,C.flat_product h he hl hf,two_mul]
  exact add_le_add ((mul_le_of_le_one_left measureReal_nonneg (hu _)).trans
    (measureReal_mono hb)) (mul_le_of_le_one_right measureReal_nonneg (hu _))


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {n : ℕ} (C : Sheet (n+1)) {ν : Measure C.Points}

open PMix.Twist PMix.Variation PMix.Zip Period
open scoped Classical Matrix
variable {z w : Book (n+1)} {p : C.Points} {s t : ℝ}


def Captured (r η : ℝ) (g : C.Points → ℂ) :=
  ∀ c : ℂ, ∃ F Z : Set C.Points, MeasurableSet F ∧ C.Layer F ∧ C.area.real Z < η ∧
    {p | ‖g p-c‖ < r} ⊆ F ∪ Z ∧ F ∩ {p | 3*r ≤ ‖g p-c‖} ⊆ Z

variable [IsProbabilityMeasure C.area] {r η b : ℝ} {g : C.Points → ℂ}

theorem captured_error (hz : C.Sings z) (hg : IsPhase g)
    (h : Hull.Fixed C.area (Twist.action C.V) (C.voice z) g)
    (hc : C.Captured r η g) (i : Fin (n+1)) (c : ℂ) :
    C.area.real (C.tile i ∩ {p | ‖g p-c‖ < r}) *
      C.area.real (C.tile i ∩ {p | 3*r ≤ ‖g p-c‖}) < 2*η := by
  obtain ⟨F,Z,hF,hl,hu,hh,he⟩ := hc c
  have ha := C.flat_event hz h {y | 3*r ≤ ‖y-c‖}
  have hb : MeasurableSet {p | 3*r ≤ ‖g p-c‖} :=
    measurableSet_le measurable_const (hg.1.sub measurable_const).norm
  exact (C.layer_error ha hb hl hF i hh he).trans_lt (by linarith)


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {n : ℕ} (C : Sheet (n+1)) {ν : Measure C.Points}

open PMix.Twist PMix.Variation PMix.Zip Period
open scoped Classical Matrix
variable {z w : Book (n+1)} {p : C.Points} {s t : ℝ}


theorem capture_from {r η : ℝ} {u H : C.Points → ℂ} (hu : ∀ x, ‖u x‖ = 1)
    (hH : IsPhase H) (hh : ∀ p q, C.label p = C.label q → C.ht p = C.ht q → H p = H q)
    {s : Finset UnitPhases}
    (hs : ∀ z : ℂ, ‖z‖ = 1 → ∃ c ∈ s, ‖z-c.val‖ < r)
    {F : ↥s → Set C.Points} (hf : ∀ i, MeasurableSet (F i) ∧ C.Layer (F i))
    {Z : Set C.Points} (hZ : C.area.real Z < η)
    (hp : ∀ p ∉ Z, ∀ i : ↥s, p ∈ F i ↔ ‖u p-i.val.val‖ < r) :
    C.Captured r η (fun p ↦ u p * H p) := by
  intro c
  let E (i : ↥s) := F i ∩ {p | ‖i.val.val * H p-c‖ < 2*r}
  have close (p : C.Points) (i : ↥s) (hi : ‖u p-i.val.val‖ < r) :
      ‖u p * H p - i.val.val * H p‖ < r := by
    rw [← sub_mul,norm_mul,hH.2,mul_one]; exact hi
  refine ⟨⋃ i, E i,Z,MeasurableSet.iUnion (fun i ↦ (hf i).1.inter
    (measurableSet_lt ((measurable_const.mul hH.1).sub measurable_const).norm
      measurable_const)),?_,hZ,?_,?_⟩
  · intro p q hl ht
    simp only [mem_iUnion,E,mem_inter_iff,mem_ofPred]
    exact exists_congr fun i ↦ and_congr ((hf i).2 p q hl ht) (by rw [hh p q hl ht])
  · intro p h
    change ‖u p * H p-c‖ < r at h
    by_cases h₀ : p ∈ Z
    · exact Or.inr h₀
    obtain ⟨i,hi,hc⟩ := hs (u p) (hu p)
    let j : ↥s := ⟨i,hi⟩
    refine Or.inl (mem_iUnion.mpr ⟨j,(hp p h₀ j).mpr hc,?_⟩)
    change ‖j.val.val * H p-c‖ < 2*r
    rw [two_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (u p * H p) _).trans_lt (add_lt_add ?_ h)
    rw [norm_sub_rev]; exact close p j hc
  · rintro p ⟨h,ht⟩
    by_contra hn
    obtain ⟨i,hi,hc⟩ := mem_iUnion.mp h
    change ‖i.val.val * H p-c‖ < 2*r at hc
    change 3*r ≤ ‖u p * H p-c‖ at ht
    apply not_lt.mpr ht
    exact (norm_sub_le_norm_sub_add_norm_sub _ (i.val.val * H p) _).trans_lt
      ((add_lt_add (close p i ((hp p hn i).mp hi)) hc).trans_eq (by ring))


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {n : ℕ} (C : Sheet (n+1)) {ν : Measure C.Points}

open PMix.Twist PMix.Variation PMix.Zip Period
open scoped Classical Matrix
variable {z w : Book (n+1)} {p : C.Points} {s t : ℝ}


variable [IsProbabilityMeasure C.area] {r b d : ℝ} {g : C.Points → ℂ}

theorem tile_close (hz : C.Sings z) (hg : IsPhase g)
    (h : Hull.Fixed C.area (Twist.action C.V) (C.voice z) g)
    (hd : 0 < d) (hb : 0 < b)
    (hc : C.Captured r (d*b/2) g) (i : Fin (n+1))
    (h₀ : b ≤ C.area.real (C.tile i) →
      ∃ c : ℂ, ‖c‖ = 1 ∧ d ≤ C.area.real (C.tile i ∩ {p | ‖g p-c‖ < r})) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ C.area.real (C.tile i ∩ {p | 3*r ≤ ‖g p-c‖}) < b := by
  rcases lt_or_ge (C.area.real (C.tile i)) b with h₁|h₁
  · exact ⟨1,norm_one,(measureReal_mono inter_subset_left (measure_ne_top _ _)).trans_lt h₁⟩
  obtain ⟨c,hu,hl⟩ := h₀ h₁
  refine ⟨c,hu,?_⟩
  by_contra! hn
  have hm := mul_le_mul hl hn hb.le (hd.le.trans hl)
  exact (not_lt.mpr hm) ((C.captured_error hz hg h hc i c).trans_eq (by ring))


end PMix.Fixed.Fabric.Sheet
end
