module

public import PCoeff.LineageScans
public import PMix.ProbeHits
public import PMix.StampFloor
public import PMix.StampRank
public import PMix.StampClimb
public import PMix.StampStill
public import PMix.StripLevels

/-! # Names, ranks and old events on actual floors -/
@[expose] public section
noncomputable section

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}



open PMix.Cuts

variable {S : Set (Fin (n+2) × ℝ)}

def picked (p : ℕ) (S : Set (Fin (n+2) × ℝ)) (I : Fin (n+2)) :=
  (range (P.clock p I)).filter fun (u : ℕ) ↦ (I,(total (height A h ω p))⁻¹*(u:ℝ)) ∈ S

def hits (p : ℕ) (S : Set (Fin (n+2) × ℝ)) :=
  ⋃ I, ⋃ u ∈ P.picked p S I, (P.level p).floorSet I u

theorem hits_meas (p : ℕ) (S : Set (Fin (n+2) × ℝ)) : MeasurableSet (P.hits p S) :=
  MeasurableSet.iUnion fun _ ↦ Finset.measurableSet_biUnion _ fun _ hu ↦
    (P.level p).floor_meas (mem_range.mp (mem_filter.mp hu).1)

theorem hits_inside (p : ℕ) (S : Set (Fin (n+2) × ℝ)) : P.hits p S ⊆ Set.Ico 0 1 := by
  refine Set.iUnion_subset fun I ↦ Set.iUnion₂_subset fun u _ ↦ ?_
  have hh := (P.level p).path.level_base R₀.valid (P.level p).cut I u
  rwa [base,P.norm.2] at hh


theorem hits_at {y : ℝ} (hu : u < P.clock p I) (hy : y ∈ (P.level p).floorSet I u) :
    y ∈ P.hits p S ↔ (I,(total (height A h ω p))⁻¹*(u:ℝ)) ∈ S := by
  constructor
  · intro he
    obtain ⟨J,hj⟩ := Set.mem_iUnion.mp he
    obtain ⟨v,hv,hb'⟩ := Set.mem_iUnion₂.mp hj
    have ht := mem_range.mp (mem_filter.mp hv).1
    obtain ⟨rfl,rfl⟩ := P.parts.unique p I u J v hu ht y hy hb'
    exact (mem_filter.mp hv).2
  exact fun h ↦ Set.mem_iUnion.mpr ⟨I,Set.mem_iUnion₂.mpr ⟨u,
    mem_filter.mpr ⟨mem_range.mpr hu,h⟩,hy⟩⟩

theorem hits_name (p : ℕ) (S : Set (Fin (n+2) × ℝ)) :
    (P.level p).Names (flag (P.hits p S)) := by
  intro I u hu y hy z hz
  simp only [flag,Set.indicator,P.hits_at (S:=S) hu hy,P.hits_at (S:=S) hu hz]

end PMix.Lineage.Chain
end

section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Lineage
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {R₀ : Docket n} {h x : Row (n+2)} {σ δ : ℝ}

namespace Stage
variable (V : Stage R₀ x h σ) {p q : Plane} {i : Fin (n+2)} {m : ℕ}

variable {a b : ℕ} {y : ℝ}


theorem flat_floor (hy : y ∈ Ico (0:ℝ) 1) (a : ℕ) :
    ⌊(a:ℝ)+y⌋₊ = a := by
  rw [Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) hy.1)]
  exact ⟨le_add_of_nonneg_right hy.1,add_lt_add_right hy.2 _⟩

theorem unflat_floor (hx : Normalized x) {r : ℝ}
    (hr : r ∈ piece R₀.row.top V.width i)
    (ha : a < (itinerary V.word i).length) (hy : y ∈ Ico (0:ℝ) 1) :
    V.unflat (climb R₀ x a r,y) = (r,(a:ℝ)+y) := by
  have hu : (r,(a:ℝ)+y) ∈ domain R₀.row V.width h := by
    refine ⟨i,hr,add_nonneg (Nat.cast_nonneg _) hy.1,?_⟩
    rw [← V.length i]
    exact (add_lt_add_right hy.2 (a:ℝ)).trans_le (by exact_mod_cast Nat.succ_le_of_lt ha)
  have he := V.left_flat hx hu
  simpa only [roll,flat_floor hy,add_sub_cancel_left] using he

theorem scan_floor (hx : Normalized x) (H : 0 < total h)
    (ha : a < (itinerary V.word i).length) (hp : p.1 ∈ V.floorSet i a)
    (hy : p.2 ∈ Ico (0:ℝ) 1) :
    (V.scan p).1 ∈ piece R₀.row.top (total h • V.width) i ∧
      total h * (V.scan p).2 = (a:ℝ)+p.2 := by
  obtain ⟨r,z⟩ := p
  obtain ⟨s,hs,ht⟩ := hp
  change (R₀.base.iet x)^[a] s = r at ht
  rw [R₀.label] at ht
  subst r
  change (V.scan (climb R₀ x a s,z)).1 ∈ _ ∧ total h * (V.scan (climb R₀ x a s,z)).2 = (a:ℝ)+z
  simp only [scan,Function.comp_apply,V.unflat_floor hx hs ha hy,planeStretch,Prod.map_apply,
    piece_smul H,mul_inv_cancel_left₀ H.ne']
  exact ⟨hs,trivial⟩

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

variable {a b : ℕ} {y : ℝ}


def rankAt (S : ℝ) (p : Plane) := ⌊S*p.2⌋₊

theorem mrank (S : ℝ) : Measurable (rankAt S) := (measurable_const.mul measurable_snd).nat_floor

theorem located (hx : Normalized x) (hp : p ∈ squareUnit) :
    ∃ i a, a < (itinerary V.word i).length ∧ p.1 ∈ V.floorSet i a :=
  V.path.reach R₀.valid V.cut (by rw [base,hx.2]; exact hp.1)

theorem scan_rank (hx : Normalized x) (H : 0 < total h)
    (ha : a < (itinerary V.word i).length) (hp : p.1 ∈ V.floorSet i a)
    (hy : p.2 ∈ Ico (0:ℝ) 1) : rankAt (total h) (V.scan p) = a := by
  rw [rankAt,(V.scan_floor hx H ha hp hy).2,flat_floor hy]

theorem read_label (hx : Normalized x) (H : 0 < total h) (hp : p ∈ squareUnit)
    (hi : (V.scan p).1 ∈ piece R₀.row.top (total h • V.width) i) :
    rankAt (total h) (V.scan p) < (itinerary V.word i).length ∧
      p.1 ∈ V.floorSet i (rankAt (total h) (V.scan p)) := by
  obtain ⟨j,a,ha,he⟩ := V.located hx hp
  have hj := (V.scan_floor (p := p) hx H ha he hp.2).1
  have hl := R₀.sound
  have e := piece_unique (fun t ↦ show 0 < (total h • V.width) t from
    mul_pos H (V.positive _)) hi hj (hl.2.2 i).1 (hl.2.2 j).1
  rw [e,V.scan_rank hx H ha he hp.2]
  exact ⟨ha,he⟩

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

variable {a b : ℕ} {y : ℝ}


theorem base_into (hx : Normalized x) :
    MapsTo (exchange R₀.π (R₀.strip x)) (base x) (base x) := by
  rw [← R₀.label]
  intro u hu
  obtain ⟨i,hi⟩ := R₀.valid.top_cover hu
  exact R₀.valid.iet_mem hx.1 hi

theorem climb_into (hx : Normalized x) (a : ℕ) :
    MapsTo (climb R₀ x a) (Ico 0 1) (Ico 0 1) := by
  unfold climb
  simpa only [base,hx.2] using (base_into hx).iterate a

theorem toss_into (hx : Normalized x) (a : ℕ) :
    MapsTo (toss R₀ x a) squareUnit squareUnit :=
  fun _ hp ↦ ⟨climb_into hx a hp.1,hp.2⟩

theorem climb_inj (hx : Normalized x) (a : ℕ) :
    InjOn (climb R₀ x a) (Ico 0 1) := by
  have he : InjOn (exchange R₀.π (R₀.strip x)) (base x) := by
    rw [← R₀.label]
    exact R₀.valid.iet_injOn hx.1
  unfold climb
  simpa only [base,hx.2] using he.iterate (base_into hx) a

theorem climb_floor_iff (hx : Normalized x) (hy : y ∈ Ico (0:ℝ) 1) :
    climb R₀ x m y ∈ V.floorSet i (m+a) ↔ y ∈ V.floorSet i a := by
  have he : V.floorSet i (m+a) = climb R₀ x m '' V.floorSet i a := by
    unfold floorSet level climb
    rw [R₀.label,Function.iterate_add,Set.image_comp]
  rw [he]
  refine ⟨?_,fun h ↦ mem_image_of_mem _ h⟩
  rintro ⟨u,hu,he⟩
  have hs := V.path.level_base R₀.valid V.cut i a hu
  rw [base,hx.2] at hs
  exact (climb_inj hx m hs hy he) ▸ hu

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

variable {a b : ℕ} {y : ℝ}


theorem still_x (hx : Normalized x) (ha : a < (itinerary V.word i).length)
    (hb : m+a < (itinerary V.word i).length) (hp : p.1 ∈ V.floorSet i a)
    (hy : p.2 ∈ Ico (0:ℝ) 1) :
    (V.scan (toss R₀ x m p)).1 = (V.scan p).1 := by
  obtain ⟨r,z⟩ := p
  obtain ⟨s,hs,ht⟩ := hp
  change (R₀.base.iet x)^[a] s = r at ht
  rw [R₀.label] at ht
  subst r
  have he : toss R₀ x m (climb R₀ x a s,z) = (climb R₀ x (m+a) s,z) :=
    Prod.ext (Function.iterate_add_apply _ _ _ _).symm rfl
  change (V.scan (toss R₀ x m (climb R₀ x a s,z))).1 = (V.scan (climb R₀ x a s,z)).1
  rw [he]
  simp only [scan,Function.comp_apply,V.unflat_floor hx hs ha hy,V.unflat_floor hx hs hb hy,
    planeStretch,Prod.map_apply]

end Stage
end PMix.Lineage
end

section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Lineage
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

namespace Strip
variable {S α β : ℝ} {r : ℕ} {n : ℕ}


def levels (S α β : ℝ) := Finset.Ico ⌈α*S⌉₊ ⌈β*S⌉₊

theorem levels_iff (hS : 0 < S) :
    r ∈ levels S α β ↔ (r:ℝ)/S ∈ Ico α β := by
  rw [levels,Finset.mem_Ico,Nat.ceil_le,← not_le, Nat.ceil_le,not_le,
    mem_Ico,le_div_iff₀ hS,div_lt_iff₀ hS]

theorem many_levels (hS : 0 < S) (ha : 0 ≤ α) (hl : 2 ≤ (β-α)*S) :
    (β-α)/2 * S ≤ ((levels S α β).card : ℝ) := by
  have hg := Nat.ceil_lt_add_one (mul_nonneg ha hS.le)
  have ht := Nat.le_ceil (β*S)
  have he : (⌈β*S⌉₊:ℝ) ≤ ((levels S α β).card:ℝ) + ⌈α*S⌉₊ := by
    rw [levels,Nat.card_Ico]
    exact_mod_cast (show ⌈β*S⌉₊ ≤ ⌈β*S⌉₊ - ⌈α*S⌉₊ + ⌈α*S⌉₊ by omega)
  linarith

end Strip
end PMix.Lineage
end
