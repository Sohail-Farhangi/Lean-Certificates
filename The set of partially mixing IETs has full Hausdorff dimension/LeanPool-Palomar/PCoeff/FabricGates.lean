module

public import PCoeff.FabricSong
public import PCoeff.FabricCoords
public import PCoeff.FabricMeasure
public import PMix.TileFlat
public import PMix.TileGate
public import PMix.TileGateMass
public import PMix.TileGateClose

/-! # Phase control away from a seam and at a specified exit -/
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


def Flat (E : Set C.Points) :=
  ∀ t : ℝ, ∀ᵐ p ∂C.area, C.ht p + t ∈ Ico 0 (C.r (C.label p)) →
    (p ∈ E ↔ C.V.move t p ∈ E)

theorem flat_event {f : C.Points → ℂ} (hz : C.Sings z)
    (hf : Hull.Fixed C.area (Twist.action C.V) (C.voice z) f) (U : Set ℂ) :
    C.Flat (f ⁻¹' U) := by
  intro t
  filter_upwards [hf t] with p hp ht
  change C.voice z t p * f (C.V.move t p) = f p at hp
  rw [voice,C.tally_flat hz p ht,one_mul] at hp
  rw [mem_preimage,mem_preimage,hp]

variable [IsProbabilityMeasure C.area] {E : Set C.Points}
theorem flat_height (h : C.Flat E) (he : MeasurableSet E)
    (i : Fin (n+1)) {S : Set ℝ} (hs : S ⊆ Ico 0 (C.r i)) (hm : MeasurableSet S) :
    (volume.real S) * C.area.real (C.tile i ∩ E) =
      C.r i * C.area.real ((C.tile i ∩ C.ht ⁻¹' S) ∩ E) := by
  have hb := (C.mtile i).inter (hm.preimage C.mht)
  have hh : volume S * C.area (C.tile i ∩ E) =
      volume (Ico (0:ℝ) (C.r i)) * C.area ((C.tile i ∩ C.ht ⁻¹' S) ∩ E) := by
    apply Slicing.compare ((C.mtile i).inter he) (hb.inter he) C.mht hm measurableSet_Ico
    intro t
    refine Eq.trans ?_ ((C.v_area t).measure_preimage
      ((hb.inter he).inter (measurableSet_Ico.preimage (C.mht.sub measurable_const))).nullMeasurableSet)
    apply measure_congr
    filter_upwards [h t] with p hp
    apply propext
    have hu := Set.ext_iff.mp (C.shift_height i hs t) p
    simp only [mem_preimage,mem_inter_iff,mem_ofPred_eq] at hu ⊢
    by_cases ha : p ∈ C.tile i ∧ C.ht p+t ∈ S
    · have hv := hp (by rw [show C.label p = i from ha.1]; exact hs ha.2)
      tauto
    tauto
  have ht : 0 < C.r i := C.room.pos.trans_le (C.large i)
  simpa only [measureReal_def,ENNReal.toReal_mul,Real.volume_Ico,sub_zero,
    ENNReal.toReal_ofReal ht.le] using congrArg ENNReal.toReal hh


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

variable {i k : Fin (n+1)} {a b : ℝ}


def gate (t : ℝ) (i k : Fin (n+1)) : Set C.Points :=
  {p | C.label p = i ∧ C.label (C.V.move t p) = k ∧ coord C.r (C.tallyAt t p) = coord C.r (Pi.single i 1)}

theorem enter_gate {x y : ℝ} (hx : x ∈ Ico 0 (C.w i))
    (hk : C.R i+x ∈ Ico (C.L k) (C.L k+C.w k))
    (hy : y ∈ Ico (C.r i-t) (C.r i)) (ht : t ≤ C.r i) (hu : t ≤ C.r k) :
    C.put (C.L i+x) y ∈ C.gate t i k := by
  have h₁ : y ∈ Ico 0 (C.r i) := ⟨(sub_nonneg.mpr ht).trans hy.1,hy.2⟩
  have h₂ : y+t-C.r i ∈ Ico 0 (C.r k) := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have h₃ : C.R i+x-C.L k ∈ Ico 0 (C.w k) :=
    ⟨sub_nonneg.mpr hk.1,by linarith [hk.2]⟩
  let p := C.put (C.L i+x) y
  have he : C.V.move t p = C.put (C.L k+(C.R i+x-C.L k)) (y+t-C.r i) := by
    unfold p
    rw [C.up,add_sub_cancel,← C.over hx,add_sub_cancel]
  change C.label p = i ∧ C.label (C.V.move t p) = k ∧ coord C.r (C.tallyAt t p) = coord C.r (Pi.single i 1)
  refine ⟨by unfold p; rw [C.coords hx h₁]; rfl,by rw [he,C.coords h₃ h₂]; rfl,?_⟩
  rw [C.tally_spec,he,C.coords h₃ h₂,Period.single]
  unfold p
  rw [C.coords hx h₁]
  change y+t-(y+t-C.r i) = C.r i
  ring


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

variable {i k : Fin (n+1)} {a b : ℝ}


theorem gate_mass [IsProbabilityMeasure C.area] (hab : a < b)
    (hl : C.R i ≤ a) (hu : b ≤ C.R i + C.w i) (hk : C.L k ≤ a) (hv : b ≤ C.L k+C.w k)
    (ht : 0 < t) (hi : t ≤ C.r i) (hj : t ≤ C.r k) :
    (b-a)*t ≤ C.area.real (C.gate t i k) := by
  let E := Ico (C.L i+(a-C.R i)) (C.L i+(b-C.R i)) ×ˢ Ico (C.r i-t) (C.r i)
  have hE : E ⊆ C.read '' C.gate t i k := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x ∈ Ico _ _ at hx
    change y ∈ Ico _ _ at hy
    have h₁ : x-C.L i ∈ Ico 0 (C.w i) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have h₂ : C.R i+(x-C.L i) ∈ Ico (C.L k) (C.L k+C.w k) :=
      ⟨by linarith [hx.1],by linarith [hx.2]⟩
    refine ⟨_,C.enter_gate h₁ h₂ hy hi hj,?_⟩
    rw [C.on_tile h₁ ⟨(sub_nonneg.mpr hi).trans hy.1,hy.2⟩,add_sub_cancel]
  have h₀ := measure_ne_top C.area (C.gate t i k)
  rw [C.area_apply] at h₀
  rw [measureReal_def,C.area_apply]
  refine le_trans ?_ (measureReal_mono hE h₀)
  unfold E
  rw [measureReal_def,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ico,Real.volume_Ico,
    add_sub_add_left_eq_sub,sub_sub_sub_cancel_right,sub_sub_cancel,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),ENNReal.toReal_ofReal ht.le]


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

variable {i k : Fin (n+1)} {a b : ℝ}


theorem gate_close [IsProbabilityMeasure C.area] {g : C.Points → ℂ}
    (hz : C.Sings z) (hg : IsPhase g)
    (hi : Hull.Fixed C.area (Twist.action C.V) (C.voice z) g)
    {c : Fin (n+1) → ℂ} {r : ℝ}
    (h : ∀ l, C.area.real (C.tile l ∩ {p | 3*r ≤ ‖g p-c l‖}) < b)
    (hm : 2*b ≤ C.area.real (C.gate t i k)) :
    ‖c i - z (Pi.single i 1)*c k‖ < 6*r := by
  let D (l : Fin (n+1)) := C.tile l ∩ {p | 3*r ≤ ‖g p-c l‖}
  let E := D i ∪ C.V.move t ⁻¹' D k
  have hm' : MeasurableSet (D k) := (C.mtile _).inter
    (measurableSet_le measurable_const (hg.1.sub measurable_const).norm)
  have hE : C.area.real E < 2*b := by
    rw [two_mul]
    refine (measureReal_union_le _ _).trans_lt (add_lt_add (h i) ?_)
    rw [(C.v_area t).measureReal_preimage hm'.nullMeasurableSet]
    exact h k
  by_contra hn
  apply (not_le.mpr hE)
  refine hm.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [hi t] with p hp
  rintro ⟨hl,hu,hc⟩
  by_contra he
  have h₁ : ‖g p-c i‖ < 3*r := lt_of_not_ge fun h₁ ↦ he (Or.inl ⟨hl,h₁⟩)
  have h₂ : ‖g (C.V.move t p)-c k‖ < 3*r := lt_of_not_ge fun h₂ ↦ he (Or.inr ⟨hu,h₂⟩)
  change C.voice z t p * g (C.V.move t p) = g p at hp
  rw [voice,hz.respects _ _ hc] at hp
  apply hn
  refine (norm_sub_le_norm_sub_add_norm_sub _ (g p) _).trans_lt ?_
  rw [norm_sub_rev (c i),← hp,← mul_sub,norm_mul,hz.unit,one_mul,hp]
  linarith


end PMix.Fixed.Fabric.Sheet
end
