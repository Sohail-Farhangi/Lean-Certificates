module

public import PCoeff.LineageEventMoves
public import PMix.TrueChart
public import PMix.TrueLocate
public import PMix.TrueBij
public import PMix.TrueArea

/-! # The planar tower chart preserves Lebesgue area exactly -/
@[expose] public section
noncomputable section

section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Lineage
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {R₀ : Docket n} {h x : Row (n+2)} {σ δ : ℝ}

def domain (P : Rows (Fin (n+2))) (w r : Row (n+2)) : Set Plane :=
  {p | ∃ i, p.1 ∈ piece P.top w i ∧ p.2 ∈ Ico 0 (r i)}

theorem domain_meas (P : Rows (Fin (n+2))) (w r : Row (n+2)) : MeasurableSet (domain P w r) := by
  rw [domain,ofPred_exists]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_Ico.prod measurableSet_Ico

def squareUnit : Set Plane := Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1

theorem square_meas : MeasurableSet squareUnit := measurableSet_Ico.prod measurableSet_Ico

theorem square_law : volume.restrict squareUnit = μ.prod μ := by
  rw [squareUnit,Measure.volume_eq_prod,μ,Measure.prod_restrict]

def climb (R₀ : Docket n) (x : Row (n+2)) (k : ℕ) (u : ℝ) := (exchange R₀.π (R₀.strip x))^[k] u

def roll (R₀ : Docket n) (x : Row (n+2)) (p : Plane) : Plane :=
  (climb R₀ x ⌊p.2⌋₊ p.1,p.2 - ⌊p.2⌋₊)

theorem mflatten : Measurable (roll R₀ x) := by
  have h : Measurable (fun p : Plane ↦ ⌊p.2⌋₊) := measurable_snd.nat_floor
  have hf (i : ℕ) : Measurable (fun p : Plane ↦ climb R₀ x i p.1) :=
    ((measurable_exchange _ _).iterate i).comp measurable_fst
  exact (PMix.Reversal.Figure.along (f := fun p : Plane ↦ fun i ↦ climb R₀ x i p.1) hf h).prodMk
    (measurable_snd.sub ((measurable_of_countable (fun i : ℕ ↦ (i:ℝ))).comp h))

end PMix.Lineage
end

section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Lineage
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {R₀ : Docket n} {h x : Row (n+2)} {σ δ : ℝ}

namespace Stage
variable (V : Stage R₀ x h σ) {p q : Plane} {i : Fin (n+2)} {m : ℕ}

theorem floor_short {y : ℝ} (hy : y ∈ Ico 0 (h i)) :
    ⌊y⌋₊ < (itinerary V.word i).length := by
  rw [← Nat.cast_lt (α := ℝ),V.length]
  exact (Nat.floor_le hy.1).trans_lt hy.2

theorem flattened (hx : Normalized x)
    (hp : p.1 ∈ piece R₀.row.top V.width i) (hy : p.2 ∈ Ico 0 (h i)) :
    (roll R₀ x p).1 ∈ V.floorSet i ⌊p.2⌋₊ ∧ roll R₀ x p ∈ squareUnit := by
  have he : (roll R₀ x p).1 ∈ V.floorSet i ⌊p.2⌋₊ :=
    ⟨p.1,hp,by rw [R₀.label]; rfl⟩
  have hu := V.path.level_base R₀.valid V.cut _ _ he
  rw [base,hx.2] at hu
  refine ⟨he,hu,sub_nonneg.mpr (Nat.floor_le hy.1),?_⟩
  change p.2 - (⌊p.2⌋₊:ℝ) < 1
  linarith [Nat.lt_floor_add_one p.2]

theorem forward (hx : Normalized x) : MapsTo (roll R₀ x) (domain R₀.row V.width h) squareUnit := by
  rintro p ⟨i,hi,hy⟩
  exact (V.flattened hx hi hy).2

theorem flat_shift (hp : p.1 ∈ piece R₀.row.top V.width i)
    (hq : q.1 ∈ piece R₀.row.top V.width i)
    (hm : m ≤ (itinerary V.word i).length) :
    climb R₀ x m p.1 - climb R₀ x m q.1 = p.1-q.1 := by
  have he := V.path.shift R₀.valid V.cut hq hp hm
  rw [R₀.label] at he
  exact he

end Stage
end PMix.Lineage
end

section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Lineage
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {R₀ : Docket n} {h x : Row (n+2)} {σ δ : ℝ}

namespace Stage
variable (V : Stage R₀ x h σ) {p q : Plane} {i : Fin (n+2)} {m : ℕ}

theorem flat_inj (hx : Normalized x) : InjOn (roll R₀ x) (domain R₀.row V.width h) := by
  rintro p ⟨i,hi,hy⟩ q ⟨j,hj,hz⟩ hpq
  have hm := (V.flattened hx hi hy).1
  have hn := (V.flattened hx hj hz).1
  have he : (i,⌊p.2⌋₊) = (j,⌊q.2⌋₊) :=
    Classical.byContradiction fun h₀ ↦ disjoint_left.mp
      (V.path.level_disjoint R₀.valid V.cut (V.floor_short hy)
        (V.floor_short hz) h₀) hm (hpq.symm ▸ hn)
  obtain ⟨rfl,hk⟩ := Prod.mk.inj he
  have h₁ : climb R₀ x ⌊p.2⌋₊ p.1 = climb R₀ x ⌊q.2⌋₊ q.1 := congrArg Prod.fst hpq
  have h₂ : p.2 - (⌊p.2⌋₊:ℝ) = q.2 - (⌊q.2⌋₊:ℝ) := congrArg Prod.snd hpq
  rw [← hk] at h₁ h₂
  have hh := V.flat_shift (p := p) (q := q) hi hj (V.floor_short hy).le
  rw [h₁,sub_self] at hh
  exact Prod.ext (sub_eq_zero.mp hh.symm) (sub_left_inj.mp h₂)

theorem flat_surj (hx : Normalized x) : SurjOn (roll R₀ x) (domain R₀.row V.width h) squareUnit := by
  rintro ⟨u,z⟩ ⟨hu,hz⟩
  change u ∈ Ico (0:ℝ) 1 at hu
  change z ∈ Ico (0:ℝ) 1 at hz
  have ht : u ∈ base x := by rwa [base,hx.2]
  obtain ⟨i,m,hm,v,hv,rfl⟩ := V.path.reach R₀.valid V.cut ht
  have h₀ := add_nonneg (Nat.cast_nonneg (α := ℝ) m) hz.1
  have hf : ⌊(m:ℝ)+z⌋₊ = m := (Nat.floor_eq_iff h₀).mpr
    ⟨le_add_of_nonneg_right hz.1,add_lt_add_right hz.2 _⟩
  refine ⟨(v,(m:ℝ)+z),⟨i,hv,h₀,?_⟩,?_⟩
  · rw [← V.length]
    apply (add_lt_add_right hz.2 (m:ℝ)).trans_le
    exact_mod_cast hm
  simp only [roll,climb,hf,R₀.label,add_sub_cancel_left]

theorem flat_bij (hx : Normalized x) : BijOn (roll R₀ x) (domain R₀.row V.width h) squareUnit :=
  ⟨V.forward hx,V.flat_inj hx,V.flat_surj hx⟩

end Stage
end PMix.Lineage
end

section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Lineage
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {R₀ : Docket n} {h x : Row (n+2)} {σ δ : ℝ}

namespace Stage
variable (V : Stage R₀ x h σ) {p q : Plane} {i : Fin (n+2)} {m : ℕ}

def jumps (b : Fin (n+2) × ℕ) : Plane :=
  let u := position R₀.row.top V.width b.1
  (climb R₀ x b.2 u - u,-(b.2:ℝ))

theorem jumps_mem (hp : p ∈ domain R₀.row V.width h) :
    roll R₀ x p - p ∈ range V.jumps := by
  obtain ⟨i,hi,hy⟩ := hp
  let u := position R₀.row.top V.width i
  have hu : u ∈ piece R₀.row.top V.width i :=
    ⟨le_rfl,lt_add_of_pos_right _ (V.positive _)⟩
  have he := V.flat_shift (p := (u,0)) (q := p) hu hi (V.floor_short hy).le
  refine ⟨(i,⌊p.2⌋₊),Prod.ext ?_ ?_⟩
  · change climb R₀ x ⌊p.2⌋₊ u - u = climb R₀ x ⌊p.2⌋₊ p.1 - p.1
    dsimp only at he
    linarith
  change -(⌊p.2⌋₊:ℝ) = p.2 - ⌊p.2⌋₊ - p.2
  ring

theorem flatten_embed (hx : Normalized x) :
    MeasurableEmbedding (fun p : domain R₀.row V.width h ↦ roll R₀ x p.val) := by
  have := (domain_meas R₀.row V.width h).standardBorel
  exact (mflatten.comp measurable_subtype_coe).measurableEmbedding
    (fun p q he ↦ Subtype.ext (V.flat_inj hx p.property q.property he))

theorem flatten_area (hx : Normalized x) :
    MeasurePreserving (roll R₀ x) (volume.restrict (domain R₀.row V.width h)) (μ.prod μ) := by
  refine ⟨mflatten,?_⟩
  rw [← square_law]
  ext s hs
  rw [Measure.map_apply mflatten hs,Measure.restrict_apply (hs.preimage mflatten),
    Measure.restrict_apply hs]
  let Z := domain R₀.row V.width h
  let f : Z → Plane := fun p ↦ roll R₀ x p.val
  have hv := volume_translate (hs.preimage (V.flatten_embed hx).measurable)
    (MeasurableEmbedding.subtype_coe (domain_meas R₀.row V.width h)) MeasurableEmbedding.id
    (V.flatten_embed hx) (countable_range V.jumps) (fun p _ ↦ V.jumps_mem p.property)
  have he : range f = squareUnit := by
    ext p
    exact ⟨by rintro ⟨q,rfl⟩; exact V.forward hx q.property,fun h ↦ by
      obtain ⟨q,hq,hh⟩ := V.flat_surj hx h
      exact ⟨⟨q,hq⟩,hh⟩⟩
  change volume (id '' (f '' (f ⁻¹' s))) = volume (Subtype.val '' (f ⁻¹' s)) at hv
  rw [image_id,image_preimage_eq_inter_range,he] at hv
  have he' : Subtype.val '' (f ⁻¹' s) = roll R₀ x ⁻¹' s ∩ Z := by
    exact (Subtype.image_preimage_coe Z (roll R₀ x ⁻¹' s)).trans (inter_comm _ _)
  rw [he'] at hv
  exact hv.symm

end Stage
end PMix.Lineage
end
