module

public import PCoeff.LineageTrue
public import PMix.TrueInverse
public import PMix.TrueScale
public import PMix.TrueSource
public import PMix.TrueCross
public import PMix.TrueReverse

/-! # Inverse scans and exact crossings in actual towers -/
@[expose] public section
noncomputable section

section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Lineage
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {R₀ : Docket n} {h x : Row (n+2)} {σ δ : ℝ}

namespace Stage
variable (V : Stage R₀ x h σ) {p q : Plane} {i : Fin (n+2)} {m : ℕ}

def unflat : Plane → Plane :=
  Function.extend (fun p : domain R₀.row V.width h ↦ roll R₀ x p.val) Subtype.val id

theorem munflat (hx : Normalized x) : Measurable V.unflat :=
  (V.flatten_embed hx).measurable_extend measurable_subtype_coe measurable_id

theorem left_flat (hx : Normalized x) (hp : p ∈ domain R₀.row V.width h) :
    V.unflat (roll R₀ x p) = p :=
  (V.flatten_embed hx).injective.extend_apply _ _ (⟨p,hp⟩ : domain R₀.row V.width h)

theorem right_flat (hx : Normalized x) (hp : p ∈ squareUnit) :
    V.unflat p ∈ domain R₀.row V.width h ∧ roll R₀ x (V.unflat p) = p := by
  obtain ⟨q,hq,rfl⟩ := V.flat_surj hx hp
  rw [V.left_flat hx hq]
  exact ⟨hq,rfl⟩

theorem unflat_area (hx : Normalized x) :
    MeasurePreserving V.unflat (μ.prod μ) (volume.restrict (domain R₀.row V.width h)) := by
  refine ⟨V.munflat hx,?_⟩
  rw [← (V.flatten_area hx).map_eq,Measure.map_map (V.munflat hx) mflatten]
  have he : V.unflat ∘ roll R₀ x =ᵐ[volume.restrict (domain R₀.row V.width h)] id := by
    filter_upwards [ae_restrict_mem (domain_meas R₀.row V.width h)] with p hp
    exact V.left_flat hx hp
  rw [Measure.map_congr he,Measure.map_id]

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

theorem domain_pull (H : 0 < total h) :
    planeStretch (total h) ⁻¹' domain R₀.row (total h • V.width) (unitHeight h) = domain R₀.row V.width h := by
  ext p
  change (∃ i, total h * p.1 ∈ piece R₀.row.top (total h • V.width) i ∧
    (total h)⁻¹ * p.2 ∈ Ico 0 (unitHeight h i)) ↔ _
  simp only [domain,mem_ofPred_eq,piece_smul H,unitHeight,mem_Ico,
    Pi.smul_apply,smul_eq_mul,mul_nonneg_iff_of_pos_left (inv_pos.mpr H),
    mul_lt_mul_iff_right₀ (inv_pos.mpr H)]

def scan : Plane → Plane := planeStretch (total h) ∘ V.unflat

theorem scan_area (hx : Normalized x) (H : 0 < total h) :
    MeasurePreserving V.scan (μ.prod μ)
      (volume.restrict (domain R₀.row (total h • V.width) (unitHeight h))) := by
  have he := (planeStretch_area H.ne').restrict_preimage
    (domain_meas R₀.row (total h • V.width) (unitHeight h))
  rw [V.domain_pull H] at he
  exact he.comp (V.unflat_area hx)

theorem scan_valid (hx : Normalized x) (H : 0 < total h) (hp : p ∈ squareUnit) :
    V.scan p ∈ domain R₀.row (total h • V.width) (unitHeight h) := by
  have he := (V.right_flat hx hp).1
  rwa [← V.domain_pull H] at he

end Stage
end PMix.Lineage
end

section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Lineage
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {R₀ : Docket n} {h x : Row (n+2)} {σ δ : ℝ}

def toss (R₀ : Docket n) (x : Row (n+2)) (k : ℕ) : Plane → Plane := Prod.map (climb R₀ x k) id

theorem toss_mp (hx : Normalized x) (k : ℕ) :
    MeasurePreserving (toss R₀ x k) (μ.prod μ) (μ.prod μ) :=
  ((exchange_preserves R₀.π (R₀.norm hx)).iterate k).prod (MeasurePreserving.id _)

theorem floor_add {y : ℝ} (hy : 0 ≤ y) (k : ℕ) : ⌊y+(k:ℝ)⌋₊ = ⌊y⌋₊ + k := by
  rw [Nat.floor_eq_iff (by positivity),Nat.cast_add]
  constructor <;> linarith [Nat.floor_le hy,Nat.lt_floor_add_one y]

theorem flatten_shift (u : ℝ) {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    roll R₀ x (u,y+k) = toss R₀ x k (roll R₀ x (u,y)) := by
  simp only [toss,roll,climb,Prod.map_apply,id_eq,floor_add hy,Nat.cast_add]
  rw [Nat.add_comm ⌊y⌋₊ k,Function.iterate_add_apply]
  congr 1
  ring

def source (R₀ : Docket n) (x : Row (n+2)) (s : ℝ) (p : Plane) := roll R₀ x (s⁻¹*p.1,s*p.2)

theorem source_shift (u : ℝ) {y s : ℝ} (hs : 0 < s) (hy : 0 ≤ y) (k : ℕ) :
    source R₀ x s (u,y+s⁻¹*k) = toss R₀ x k (source R₀ x s (u,y)) := by
  simp only [source,mul_add,mul_inv_cancel_left₀ hs.ne',flatten_shift _
    (mul_nonneg hs.le hy)]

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

theorem flatten_return {u y : ℝ} (hy : 0 ≤ y)
    (hu : u ∈ piece R₀.row.top V.width i) :
    roll R₀ x (u,h i+y) = roll R₀ x (R₀.row.iet V.width u,y) := by
  have he := (V.path.excursion R₀.valid V.cut hu).arrival
  rw [R₀.label] at he
  rw [← V.length,add_comm _ y,flatten_shift _ hy,← he]
  simp only [toss,roll,Prod.map_apply,id_eq,climb,← Function.iterate_add_apply,
    Nat.add_comm (itinerary V.word i).length ⌊y⌋₊]

theorem scaled_return (H : 0 < total h) {u y : ℝ} (hy : 0 ≤ y)
    (hu : u ∈ piece R₀.row.top V.width i) :
    source R₀ x (total h) (total h*u,unitHeight h i+y) =
      source R₀ x (total h) (R₀.row.iet (total h • V.width) (total h*u),y) := by
  rw [R₀.sound.iet_smul H V.positive hu]
  simp only [source,unitHeight,Pi.smul_apply,smul_eq_mul,mul_add,inv_mul_cancel_left₀ H.ne',
    mul_inv_cancel_left₀ H.ne']
  exact V.flatten_return (mul_nonneg H.le hy) hu

theorem source_return (H : 0 < total h) {u y : ℝ} (hy : 0 ≤ y)
    (hu : u ∈ piece R₀.row.top (total h • V.width) i) :
    source R₀ x (total h) (u,unitHeight h i+y) =
      source R₀ x (total h) (R₀.row.iet (total h • V.width) u,y) := by
  have hm := mul_inv_cancel_left₀ H.ne' u
  have ht := (piece_smul H).mp (hm.symm ▸ hu :
    total h * ((total h)⁻¹*u) ∈ piece R₀.row.top (total h • V.width) i)
  simpa only [hm] using V.scaled_return H hy ht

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

theorem stretch_source (H : 0 < total h) (p : Plane) :
    source R₀ x (total h) (planeStretch (total h) p) = roll R₀ x p := by
  simp [source,planeStretch,inv_mul_cancel_left₀ H.ne',mul_inv_cancel_left₀ H.ne']

theorem source_scan (hx : Normalized x) (H : 0 < total h) (hp : p ∈ squareUnit) :
    source R₀ x (total h) (V.scan p) = p :=
  (stretch_source H _).trans (V.right_flat hx hp).2

theorem scan_source (hx : Normalized x) (H : 0 < total h)
    (hp : p ∈ domain R₀.row (total h • V.width) (unitHeight h)) :
    V.scan (source R₀ x (total h) p) = p ∧ source R₀ x (total h) p ∈ squareUnit := by
  let r := ((total h)⁻¹*p.1,total h*p.2)
  have he : planeStretch (total h) r = p := by
    simp [r,planeStretch,inv_mul_cancel_left₀ H.ne',mul_inv_cancel_left₀ H.ne']
  have hu : r ∈ domain R₀.row V.width h := by
    rw [← V.domain_pull H,mem_preimage,he]
    exact hp
  change planeStretch _ (V.unflat (roll R₀ x r)) = p ∧ roll R₀ x r ∈ squareUnit
  rw [V.left_flat hx hu]
  exact ⟨he,V.forward hx hu⟩

end Stage
end PMix.Lineage
end
