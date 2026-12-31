module

public import PCoeff.FabricFault
public import PMix.CollisionCompare
public import PMix.CollisionDisplace
public import PMix.CollisionGap

/-! # Displacing a pair of layer tests -/
@[expose] public section
noncomputable section

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {n : ℕ} (C : Sheet (n+1)) {ν : Measure C.Pair}


open PMix.Variation PMix.Isolation

variable {E : Set C.Points} {L k : ℝ} {p q : C.Pair}

theorem trace_eq (he : C.Layer E) (hp : p ∈ C.safe E L k)
    {d t : ℝ} (hd : d ∈ Icc 0 L) (ht : t ∈ Ico 0 L)
    (hh : t ∉ C.errors E L p d) :
    C.ink E (C.label p.1) (C.ht p.1 + d + t) ↔
      C.ink E (C.label p.2) (C.ht p.2 + d + t) := by
  have hm : d+t ∈ Ico 0 (2*L) := by
    rw [two_mul]
    exact ⟨add_nonneg hd.1 ht.1,add_lt_add_of_le_of_lt hd.2 ht.2⟩
  rw [add_assoc,add_assoc,← C.ink_at he hp.1 hm,← C.ink_at he hp.2.1 hm]
  exact Classical.byContradiction fun hn ↦ hh ⟨hm,hn⟩

def misfit (E : Set C.Points) (i : Fin (n+1)) (L u v : ℝ) : Set ℝ :=
  {t | t ∈ Ico 0 L ∧ ¬ (C.ink E i (u+t) ↔ C.ink E i (v+t))}

theorem compare_segments (he : C.Layer E) (hp : p ∈ C.safe E L k)
    (hq : q ∈ C.safe E L k) (h₁ : C.label p.1 = C.label q.1)
    (h₂ : C.label p.2 = C.label q.2) {d f : ℝ} (hd : d ∈ Icc 0 L) (hf : f ∈ Icc 0 L)
    (ha : C.ht p.1 + d = C.ht q.1 + f) :
    volume.real (C.misfit E (C.label p.2) L (C.ht p.2+d) (C.ht q.2+f)) < 2*k := by
  have hs : C.misfit E (C.label p.2) L (C.ht p.2+d) (C.ht q.2+f) ⊆
      C.errors E L p d ∪ C.errors E L q f := by
    intro t ht
    by_contra hn
    rw [mem_union,not_or] at hn
    have hu := C.trace_eq he hp hd ht.1 hn.1
    have hv := C.trace_eq he hq hf ht.1 hn.2
    rw [← h₁,← h₂,← ha] at hv
    exact ht.2 (hu.symm.trans hv)
  apply lt_of_le_of_lt ((measureReal_mono hs
    (measure_union_ne_top (C.errors_finite _ _ _ _) (C.errors_finite _ _ _ _))).trans
    (measureReal_union_le _ _))
  rw [C.errors_mass,C.errors_mass,two_mul]
  exact add_lt_add hp.2.2 hq.2.2


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {n : ℕ} (C : Sheet (n+1)) {ν : Measure C.Pair}


open PMix.Variation PMix.Isolation

variable {E : Set C.Points} {L k : ℝ} {p q : C.Pair}

def Displaced (E : Set C.Points) (L a k b : ℝ) :=
  ∀ (i : Fin (n+1)) (u v : ℝ), 0 ≤ u → u+L ≤ C.r i → 0 ≤ v → v+L ≤ C.r i →
    b < |u-v| → |u-v| < 4*a → 2*k ≤ volume.real (C.misfit E i L u v)

theorem fits_above {x : C.Points} (hx : x ∉ C.collar L) {d : ℝ} (hd : d ∈ Icc 0 L) :
    0 ≤ C.ht x + d ∧ C.ht x + d + L ≤ C.r (C.label x) := by
  have hh : C.ht x + 2*L ≤ C.r (C.label x) := le_of_not_gt hx
  exact ⟨add_nonneg (C.ht_in x).1 hd.1, by linarith [hd.2]⟩

theorem force_close (he : C.Layer E) (hp : p ∈ C.safe E L k)
    (hq : q ∈ C.safe E L k) {a b : ℝ} (ha : 2*a ≤ L) (h : C.Near p q a)
    (hd : C.Displaced E L a k b) : |C.dy p-C.dy q| ≤ b := by
  obtain ⟨hi,hj,hx,hy⟩ := h
  let d := max (C.ht p.1) (C.ht q.1) - C.ht p.1
  let f := max (C.ht p.1) (C.ht q.1) - C.ht q.1
  have hu : d ∈ Icc 0 L :=
    ⟨sub_nonneg.mpr (le_max_left _ _),sub_le_iff_le_add.mpr
      (max_le (by linarith [abs_lt.mp hx]) (by linarith [abs_lt.mp hx]))⟩
  have hv : f ∈ Icc 0 L :=
    ⟨sub_nonneg.mpr (le_max_right _ _),sub_le_iff_le_add.mpr
      (max_le (by linarith [abs_lt.mp hx]) (by linarith [abs_lt.mp hx]))⟩
  have heq : C.ht p.1 + d = C.ht q.1 + f := by unfold d f; ring
  have hh := C.compare_segments he hp hq hi hj hu hv heq
  have hp' := C.fits_above hp.2.1 hu
  have hq' := C.fits_above hq.2.1 hv
  rw [← hj] at hq'
  have hδ : C.dy p-C.dy q = C.ht p.2 + d - (C.ht q.2+f) := by
    change C.ht p.2 - C.ht p.1 - (C.ht q.2 - C.ht q.1) = _
    linarith
  rw [hδ]
  by_contra! hne
  exact hh.not_ge (hd _ _ _ hp'.1 hp'.2 hq'.1 hq'.2 hne
    (abs_lt.mpr (by constructor <;> linarith [abs_lt.mp hx,abs_lt.mp hy])))


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {n : ℕ} (C : Sheet (n+1)) {ν : Measure C.Pair}


open PMix.Variation PMix.Isolation

variable {E : Set C.Points} {L k : ℝ} {p q : C.Pair}

theorem force_gap [IsProbabilityMeasure ν] [IsProbabilityMeasure C.area]
    {a b r : ℝ} (M : Net a)
    (hL : 0 < L) (hl : ∀ i, 16*L ≤ C.r i) (hk : 0 < k) (ha : 2*a ≤ L)
    (hb : ∀ i, C.r i ≤ 1) (hr : b ≤ r)
    (hf : ν.map Prod.fst = C.area) (hs : ν.map Prod.snd = C.area)
    (hv : ∀ t, MeasurePreserving (C.V.together.move t) ν ν)
    (hc : Isolation.mass ν C.dy r < M.quota n * M.quota n)
    (hm : MeasurableSet E) (he : C.Layer E) (hd : C.Displaced E L a k b) :
    k/4 < ν.real (C.clash E) * (2*L) := by
  by_contra! hn
  have hu := C.safe_mass hL hl hk hf hs hv hm hn
  obtain ⟨x,hx,y,hy,ht,hdiff⟩ := C.near_two M hb hc hu
  exact hdiff.not_ge ((C.force_close he hx hy ha ht hd).trans hr)


end PMix.Fixed.Fabric.Sheet
end
