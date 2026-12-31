module

public import PCoeff.LineageTerminal
public import PMix.PickScale
public import PMix.BlocksMove
public import PMix.ChainGap
public import PMix.GatherCells
public import PMix.ProbeScale
public import PMix.Sieve

/-! # Selecting a time scale and collecting cells -/
@[expose] public section
noncomputable section

section
open PMix.Wedge PMix.Window PMix.Tree Matrix Filter
open scoped Classical Matrix
namespace PMix.Lineage
variable {k : ℕ} {ι : Type*} {A : ι → Square (k+2)} {h : Row (k+2)} {δ : ℝ}
    {ω : ℕ → ι} {D : Settings A}

theorem scale_up (r : Fit D δ h ω) (p m : ℕ) :
    total (height A h ω (p+m)) ≤ D.B^m * total (height A h ω p) := by
  rw [height_add]
  have hv := (Stretch.words r.rich.adm D.stretch (Window.segment ω p m)).grows _
    (r.at_height p).nonneg
  rwa [seg_len] at hv

theorem pick_scale (r : Fit D δ h ω) (p : ℕ) {q : ℝ}
    (hq : 2 * total (height A h ω p) ≤ q) :
    ∃ N ≥ p, 2 * total (height A h ω N) ≤ q ∧ q ≤ (2*D.B)*total (height A h ω N) := by
  have hh : ∃ N ≥ p, q < 2 * total (height A h ω N) :=
    ((eventually_ge_atTop p).and (((scales_top r).const_mul_atTop
      (by norm_num : (0:ℝ)<2)).eventually (eventually_gt_atTop q))).exists
  let m := Nat.find hh
  obtain ⟨hm,hm'⟩ := show p ≤ m ∧ q < 2 * total (height A h ω m) from Nat.find_spec hh
  have hp : p < m := lt_of_le_of_ne hm fun he ↦ hm'.not_ge (he ▸ hq)

  refine ⟨m-1,by omega,le_of_not_gt (fun hh' ↦
    Nat.find_min hh (show m-1 < m by omega) ⟨by omega,hh'⟩),?_⟩
  have he := scale_up r (m-1) 1
  rw [show m-1+1=m by omega,pow_one] at he
  linarith only [hm',he]

end PMix.Lineage
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade PMix.Cuts
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


theorem blocks_move :
    ∃ ε R : ℝ, 0 < ε ∧ 0 < R ∧ ∀ᶠ p : ℕ in atTop,
      ∀ l, P.Fits p l → ∀ I, ∀ q : ℕ, R * total (height A h ω p) ≤ (q:ℝ) →
        ε < μ.real (failAt (exchange R₀.π (R₀.strip x)) (flag (P.blockSet p I l)) q) := by
  obtain ⟨τ,ht,d,M,hf⟩ := P.block_fault
  obtain ⟨K,hK,hk⟩ := P.clock_transfer (2*D.B)
  have hs := P.positive
  have hd := P.regular.rich.pos
  have hb := D.two
  let k := Fintype.card (Fin (n+2))
  have hn : 0 < (k:ℝ) := by unfold k; exact_mod_cast Fintype.card_pos
  refine ⟨τ^2*(δ*σ/256)/(k*K),2*D.B^M,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop d] with p hp
  intro l hl I q hq
  have h₁ : 2 * total (height A h ω (p+M)) ≤ (q:ℝ) := by
    rw [mul_assoc] at hq
    exact (mul_le_mul_of_nonneg_left (scale_up P.regular p M) (by norm_num)).trans hq
  obtain ⟨N,hN,hlo,hhi⟩ := pick_scale P.regular (p+M) h₁
  have h₂ := P.cost_sum ht N (P.block_meas (P.fits_small hl I))
  have h₃ := hk N q hlo hhi _ (P.later_names (show p ≤ N by omega) (P.block_name (P.fits_small hl I)))

  rw [div_lt_iff₀ (mul_pos hn hK)]
  refine (mul_lt_mul_of_pos_left (hf p l N hp hl hN I) (sq_pos_of_pos ht)).trans_le
    (h₂.trans ((sum_le_sum fun J _ ↦ h₃ J).trans_eq ?_))
  rw [sum_const,card_univ,nsmul_eq_mul]
  unfold k
  ring

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade PMix.Cuts
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


include P in
theorem attain_gap :
    ∃ z < (1:ℝ), ∀ r : ℝ, AttainsNear (exchange R₀.π (R₀.strip x)) r → r ≤ z := by
  obtain ⟨ε,R,he,_,hm⟩ := P.blocks_move
  obtain ⟨p,hp,l,hl⟩ := (hm.and P.fits_often).exists
  refine ⟨1-ε/2,by linarith,fun r ha ↦ ?_⟩
  apply AttainsNear.gap (exchange_preserves R₀.π (R₀.norm P.norm)) (P.block_meas (P.fits_small hl 0)) _ ha
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (R * total (height A h ω p)))] with q hq
  exact hp l hl 0 q hq

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade PMix.Cuts PMix.Tower
open scoped Classical Topology
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


variable {E : Set ℝ}


def meets (p : ℕ) (K : Set ℝ) (I : Fin (n+2)) :=
  (range (P.clock p I)).filter (fun u ↦ ((P.level p).floorSet I u ∩ K).Nonempty)

def gather (p : ℕ) (K : Set ℝ) := ⋃ I, ⋃ u ∈ P.meets p K I, (P.level p).floorSet I u

theorem gather_meas (p : ℕ) (K : Set ℝ) : MeasurableSet (P.gather p K) :=
  MeasurableSet.iUnion fun _ ↦ Finset.measurableSet_biUnion _ fun _ hu ↦
    (P.level p).floor_meas (mem_range.mp (mem_filter.mp hu).1)

theorem gather_inside (p : ℕ) (K : Set ℝ) : P.gather p K ⊆ Set.Ico 0 1 := by
  refine Set.iUnion_subset fun I ↦ Set.iUnion₂_subset fun u _ ↦ ?_
  have hh := (P.level p).path.level_base R₀.valid (P.level p).cut I u
  rwa [base,P.norm.2] at hh

theorem gather_covers (p : ℕ) (K : Set ℝ) : K ∩ Set.Ico 0 1 ⊆ P.gather p K := by
  rintro t ⟨hk,ht⟩
  have ht' : t ∈ base x := by rwa [base,P.norm.2]
  obtain ⟨J,v,hv,hy⟩ := (P.level p).path.reach R₀.valid (P.level p).cut ht'
  exact Set.mem_iUnion.mpr ⟨J,Set.mem_iUnion₂.mpr ⟨v,
    mem_filter.mpr ⟨mem_range.mpr hv,t,hy,hk⟩,hy⟩⟩

theorem gather_name (p : ℕ) (K : Set ℝ) : (P.level p).Names (flag (P.gather p K)) := by
  intro I u hu y hy z hz
  have hm : ∀ b ∈ (P.level p).floorSet I u, b ∈ P.gather p K ↔ u ∈ P.meets p K I := by
    intro b hb
    constructor
    · intro he
      obtain ⟨J,hj⟩ := Set.mem_iUnion.mp he
      obtain ⟨v,hv,hb'⟩ := Set.mem_iUnion₂.mp hj
      have ht := mem_range.mp (mem_filter.mp hv).1
      obtain ⟨rfl,rfl⟩ := P.parts.unique p I u J v hu ht b hb hb'
      exact hv
    exact fun h ↦ Set.mem_iUnion.mpr ⟨I,Set.mem_iUnion₂.mpr ⟨u,h,hb⟩⟩
  simp only [flag,Set.indicator,hm y hy,hm z hz]

theorem gather_near {r : ℝ} (hp : P.mesh p < r) (K : Set ℝ) :
    P.gather p K ⊆ Metric.thickening r K := by
  intro y hy
  obtain ⟨I,hi⟩ := Set.mem_iUnion.mp hy
  obtain ⟨v,hv,hy'⟩ := Set.mem_iUnion₂.mp hi
  obtain ⟨hv,⟨t,ht,ht'⟩⟩ := mem_filter.mp hv
  let tiles := (P.level p).tiles P.norm K (c:=0) (fun _ _ _ ↦ by
    rw [zero_mul]; exact measureReal_nonneg)
  exact Metric.mem_thickening_iff.mpr ⟨t,ht',(tiles.diam ⟨I,v,mem_range.mp hv⟩
    y hy' t ht).trans_lt hp⟩

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}



variable {j : ℕ} {ε F G : ℝ}

theorem window_scale {S : ℝ} (he : 0 < ε) (hf : 0 < F) (hg : 0 < G) (hs : 0 < S)
    (hl : F*S ≤ l) (hj : (j:ℝ) ≤ G*S) {t : ℝ} (ht : t ∈ Motion.window l j ε) :
    ε/(8*G) ≤ Rounding.error t*S ∧ Rounding.error t*S ≤ 1/(ε*F) := by
  have hp : (0:ℝ) < l := (mul_pos hf hs).trans_le hl
  have h := window_bounds (Nat.cast_pos.mp hp) ht
  have ha : 0 ≤ Rounding.error t := abs_nonneg _
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith only [h.1,mul_le_mul_of_nonneg_right hj ha]
  rw [le_div_iff₀ (by positivity)]
  linarith only [h.2,mul_le_mul_of_nonneg_right hl (mul_nonneg he.le ha)]

include P in
theorem probe_hits (he : 0 < ε) (hf : 0 < F) (hg : 0 < G) :
    ∃ d M : ℕ, ∀ p N : ℕ, d ≤ p → p+M ≤ N → ∀ l j : ℕ,
      F*total (height A h ω p) ≤ l → (j:ℝ) ≤ G*total (height A h ω p) →
      ∀ t ∈ Motion.window l j ε,
        (D.a/16) * ↑(N-p) ≤ weight (fault (height A h ω) (D.η/2) t) p N := by
  obtain ⟨d,hd⟩ := P.regular.windows (ε/(8*G)) (1/(ε*F)) (by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hd
  refine ⟨d,M,?_⟩
  intro p N hp hn l j hl hj t ht
  obtain ⟨ha,hb⟩ := window_scale he hf hg (P.regular.at_height p).pos hl hj ht
  have h₁ := hM (N-p) (by omega) p hp (t-round t) ha hb
  refine le_trans ?_ (h₁.le.trans (from_hits (P.fault_wrap t) (by omega)))
  exact mul_le_mul_of_nonneg_right (by linarith [D.frac]) (Nat.cast_nonneg _)

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade PMix.Cuts PMix.Tower
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


variable {E : Set ℝ}


def sieve (E : Set ℝ) (q : ℕ) (J : Fin (n+2)) : Finset ℕ :=
    (range (P.clock q J)).filter fun v ↦ (P.level q).floorSet J v ⊆ E

theorem in_sieve (hu : u ∈ P.sieve E q J) : u < P.clock q J :=
    mem_range.mp (mem_filter.mp hu).1

theorem name_mem (he : (P.level q).Names (flag E)) (hu : u < P.clock q J)
    {t : ℝ} (ht : t ∈ (P.level q).floorSet J u) :
    u ∈ P.sieve E q J ↔ t ∈ E := by
  refine ⟨fun h ↦ (mem_filter.mp h).2 ht,fun h ↦ mem_filter.mpr ⟨mem_range.mpr hu,?_⟩⟩
  intro y hy
  have hv := he J u hu t ht y hy
  by_contra hn
  simp [flag,h,hn] at hv

theorem sieve_shift (he : (P.level p).Names (flag E)) {s v : ℕ} (hs : p ≤ s) (hq : s ≤ q)
    (hu : u ∈ (P.parts.tile hq J).slots)
    (hv : v < P.parts.h s ((P.parts.tile hq J).label u)) :
    u+v ∈ P.sieve E q J ↔ v ∈ P.sieve E s ((P.parts.tile hq J).label u) := by
  have hb := P.parts.tile_embeds hq J hu
  have hl := (Nat.add_lt_add_left hv u).trans_le hb.1
  obtain ⟨t,ht⟩ := P.parts.occupied _ _ _ hl
  exact (P.name_mem (P.later_names (hs.trans hq) he) hl ht).trans
    (P.name_mem (P.later_names hs he) hv (hb.2 v hv ht)).symm

def signal (E : Set ℝ) (t : ℝ) (q : ℕ) (J : Fin (n+2)) :=
    ∑ v ∈ P.sieve E q J, phase (t*v)

theorem signal_eq (q : ℕ) (J : Fin (n+2)) (t : ℝ) :
    P.signal E t q J = ∑ v ∈ range (P.clock q J),
      if v ∈ P.sieve E q J then phase (t*v) else 0 := by
  rw [← sum_filter]
  have he : (range (P.clock q J)).filter (· ∈ P.sieve E q J) = P.sieve E q J := by
    ext v
    rw [mem_filter,mem_range]
    exact and_iff_right_of_imp P.in_sieve
  rw [he]
  rfl

theorem signal_factor (he : (P.level p).Names (flag E)) {s : ℕ} (hs : p ≤ s) (hq : s ≤ q)
    (t : ℝ) (J : Fin (n+2)) :
    P.signal E t q J = ∑ u ∈ (P.parts.tile hq J).slots,
      phase (t*u) * P.signal E t s ((P.parts.tile hq J).label u) := by
  rw [P.signal_eq]
  change (∑ v ∈ range (P.parts.h q J), if v ∈ P.sieve E q J then phase (t*v) else 0) = _
  rw [(P.parts.tile hq J).sum]
  refine sum_congr rfl fun u hu ↦ ?_
  rw [P.signal_eq,mul_sum]
  refine sum_congr rfl fun v hv ↦ ?_
  simp only [P.sieve_shift he hs hq hu (mem_range.mp hv),Nat.cast_add,mul_add,phase_add,
    mul_ite,mul_zero]

end PMix.Lineage.Chain
end
