module

public import LightMixing.ThreeIntervals
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mixing.FMZDisintegration

@[expose] public section

/-! ## LightMixing.ExchangeRecords -/

/-! # Long separated rotation segments from consecutive record returns -/

section

open MeasureTheory Filter Set Mixing
open scoped Topology

namespace LightMixing.Exchange

noncomputable section

namespace Records

variable {a : ℝ}

def err (a : ℝ) (m : ℕ) := m*a - round (m*a)

theorem nonzero (ha : Irrational a) {m : ℕ} (hm : 0 < m) : err a m ≠ 0 :=
  sub_ne_zero.mpr ((ha.natCast_mul hm.ne').ne_int _)

theorem near (a : ℝ) {m n : ℕ} (h : n < m) :
    |err a (m-n)| ≤ |err a m - err a n| := by
  have he : err a m - err a n =
      (↑(m-n):ℝ)*a - ((round (m*a)-round (n*a):ℤ):ℝ) := by
    rw [Nat.cast_sub h.le,Int.cast_sub,err,err]
    ring
  rw [he]
  exact round_le _ _

theorem opposite {x y : ℝ} (hx : x ≠ 0)
    (h : |x| < |y|) (h' : |y| ≤ |x-y|) : x*y < 0 := by
  by_contra! hn
  rcases mul_nonneg_iff.mp hn with ha|ha
  · obtain ⟨h₁,h₂⟩ := ha
    rw [abs_of_nonneg h₁,abs_of_nonneg h₂] at h
    rw [abs_of_nonneg h₂,abs_of_neg (sub_neg.mpr h)] at h'
    linarith [h₁.lt_of_ne hx.symm]
  obtain ⟨h₁,h₂⟩ := ha
  rw [abs_of_nonpos h₁,abs_of_nonpos h₂] at h
  rw [abs_of_nonpos h₂,abs_of_pos (sub_pos.mpr (by linarith))] at h'
  linarith [h₁.lt_of_ne hx]

structure Pair (a : ℝ) where
  q : ℕ
  r : ℕ
  pos : 0 < r
  lt : r < q
  irr : Irrational a
  better : |err a q| < |err a r|
  best : ∀ m, 0 < m → m < q → |err a r| ≤ |err a m|

theorem exists_pair (ha : Irrational a) (N : ℕ) :
    ∃ u : Pair a, N < u.q := by
  classical
  obtain ⟨m,hm,hmin⟩ := Finset.exists_min_image (Finset.Icc 1 (N+1)) (fun j ↦ |err a j|)
    ⟨1,Finset.mem_Icc.mpr (by omega)⟩
  have hc : 0 < |err a m| := abs_pos.mpr (nonzero ha (Finset.mem_Icc.mp hm).1)
  obtain ⟨u,hu⟩ := good_returns ha
  obtain ⟨i,hi⟩ := ((drift_tendsto u hu).abs.eventually
    (gt_mem_nhds (show |(0:ℝ)| < |err a m| by rwa [abs_zero]))).exists
  have hs : ∃ n : ℕ, 0 < n ∧ |err a n| < |err a m| :=
    ⟨(u i).q,(u i).pos,(round_le _ _).trans_lt hi⟩
  let q := Nat.find hs
  have hh : N+1 < q := by
    by_contra! h
    exact (hmin q (Finset.mem_Icc.mpr ⟨(Nat.find_spec hs).1,h⟩)).not_gt (Nat.find_spec hs).2
  obtain ⟨r,hr,hbest⟩ := Finset.exists_min_image (Finset.Ico 1 q) (fun j ↦ |err a j|)
    ⟨1,Finset.mem_Ico.mpr (by omega)⟩
  obtain ⟨hr₁,hr₂⟩ := Finset.mem_Ico.mp hr
  have hlt : |err a q| < |err a r| :=
    (Nat.find_spec hs).2.trans_le (le_of_not_gt (fun h ↦ Nat.find_min hs hr₂ ⟨hr₁,h⟩))
  exact ⟨⟨q,r,hr₁,hr₂,ha,hlt,fun j h₁ h₂ ↦ hbest _ (Finset.mem_Ico.mpr ⟨h₁,h₂⟩)⟩,
    Nat.lt_of_succ_lt hh⟩

namespace Pair

variable (u : Pair a)

theorem positive : 0 < u.q := u.pos.trans u.lt

theorem sign : err a u.q * err a u.r < 0 := by
  apply opposite (nonzero u.irr u.positive) u.better
  exact (u.best (u.q-u.r) (Nat.sub_pos_of_lt u.lt)
    (Nat.sub_lt u.positive u.pos)).trans (near a u.lt)

theorem area : 1 ≤ u.q * |err a u.r| + u.r * |err a u.q| := by
  let k : ℤ := (u.q:ℤ)*round (u.r*a)-(u.r:ℤ)*round (u.q*a)
  have he : (k:ℝ) = u.r * err a u.q - u.q * err a u.r := by
    unfold k err
    push_cast
    ring
  have hn : k ≠ 0 := by
    intro h
    rw [h,Int.cast_zero] at he
    have hq : 0 < (u.q:ℝ) := by exact_mod_cast u.positive
    have hr : 0 < (u.r:ℝ) := by exact_mod_cast u.pos
    rcases mul_neg_iff.mp u.sign with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · linarith [mul_pos hr h₁,mul_neg_of_pos_of_neg hq h₂]
    linarith [mul_neg_of_pos_of_neg hr h₁,mul_pos hq h₂]
  have h : 1 ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  rw [he] at h
  have hb := h.trans (abs_sub _ _)
  simpa only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),add_comm] using hb

theorem longer (m : ℕ) (hm : 0 < m) (hm' : m < u.q+u.r) :
    |err a u.q| ≤ |err a m| := by
  rcases lt_trichotomy m u.q with h|h|h
  · exact u.better.le.trans (u.best m hm h)
  · rw [h]
  by_contra! hh
  have h₁ : err a m * err a u.q < 0 := by
    apply opposite (nonzero u.irr hm) hh
    refine u.better.le.trans ((u.best (m-u.q) (Nat.sub_pos_of_lt h) ?_).trans (near a h))
    have := u.lt
    omega
  have h₂ : err a m * err a u.r < 0 := by
    apply opposite (nonzero u.irr hm) (hh.trans u.better)
    have h' := u.lt.trans h
    exact (u.best (m-u.r) (Nat.sub_pos_of_lt h') (by omega)).trans (near a h')
  have ht := mul_pos_of_neg_of_neg h₁ h₂
  rw [mul_mul_mul_comm] at ht
  exact ht.not_ge (mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) u.sign.le)

end Pair
end Records

def Spread (a : ℝ) (n : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → m < n → ∀ p : ℤ, 3/5 ≤ n*|m*a-p|

theorem spread (ha : Irrational a) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ Spread a n := by
  obtain ⟨u,hu⟩ := Records.exists_pair ha N
  by_cases h : 3/5 ≤ u.q*|Records.err a u.r|
  · exact ⟨u.q,hu,fun m hm hm' p ↦ h.trans
      (mul_le_mul_of_nonneg_left ((u.best m hm hm').trans (round_le _ p)) (Nat.cast_nonneg _))⟩
  refine ⟨u.q+u.r,by omega,fun m hm hm' p ↦ ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((u.longer m hm hm').trans (round_le _ p)) (Nat.cast_nonneg _))
  have he : (u.r:ℝ) ≤ u.q := by exact_mod_cast u.lt.le
  rw [Nat.cast_add,add_mul]
  linarith [u.area,mul_le_mul_of_nonneg_right he (abs_nonneg (Records.err a u.q))]

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeArcs -/

/-! # Disjoint interval translates on the unit circle -/

section

open MeasureTheory Filter Set Mixing
open scoped Topology

namespace LightMixing.Exchange

noncomputable section

def arc (z : T) (l : ℝ) := {x : T | ∃ t ∈ Ico 0 l, x = z+(t:T)}

variable {z : T} {l a : ℝ} {i j q : ℕ}

theorem arc_iff (hl : l ≤ 1) (x : T) : x ∈ arc z l ↔ rep (x-z) ∈ Ico 0 l := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    rw [add_sub_cancel_left,rep_coe,Int.fract_eq_self.mpr ⟨ht.1,ht.2.trans_le hl⟩]
    exact ht
  intro h
  exact ⟨rep (x-z),h,by rw [coe_rep,add_sub_cancel]⟩

theorem arc_meas (z : T) (hl : l ≤ 1) : MeasurableSet (arc z l) := by
  rw [show arc z l = (fun x : T ↦ x + -z) ⁻¹' (rep ⁻¹' Ico 0 l) from
    Set.ext (fun x ↦ by simpa only [mem_preimage,sub_eq_add_neg] using arc_iff (z := z) hl x)]
  exact (rot_preserving _).measurable (rep_measurable measurableSet_Ico)

theorem arc_size (z : T) (hp : 0 ≤ l) (hl : l ≤ 1) : volume.real (arc z l) = l := by
  have he : arc z l = (fun x : T ↦ x + -z) ⁻¹' (rep ⁻¹' Ico 0 l) :=
    Set.ext (fun x ↦ by simpa only [mem_preimage,sub_eq_add_neg] using arc_iff (z := z) hl x)
  have ha : MeasurableSet (Ico (0:ℝ) l) := measurableSet_Ico
  have hs : Ico 0 l ⊆ Ico 0 1 := Ico_subset_Ico_right hl
  rw [he,(rot_preserving _).measureReal_preimage (rep_measurable ha).nullMeasurableSet,
    rep_preserves.measureReal_preimage ha.nullMeasurableSet,Measure.real,
    Measure.restrict_apply ha,inter_eq_self_of_subset_left hs,Real.volume_Ico,
    sub_zero,ENNReal.toReal_ofReal hp]

theorem arc_mono {k : ℝ} (h : l ≤ k) : arc z l ⊆ arc z k := by
  rintro x ⟨t,h₁,h₂⟩
  exact ⟨t,Ico_subset_Ico_right h h₁,h₂⟩

theorem arc_inside {k t : ℝ} (ht : 0 ≤ t) (hk : t+k ≤ l) :
    arc (z+(t:T)) k ⊆ arc z l := by
  rintro x ⟨u,h₁,rfl⟩
  exact ⟨t+u,⟨add_nonneg ht h₁.1,(add_lt_add_right h₁.2 t).trans_le hk⟩,
    by rw [AddCircle.coe_add,add_assoc]⟩

theorem Spread.ordered (h : Spread a q) (hl : q*l ≤ 3/5)
    (z : T) (hi : i < q) (hj : j < i) :
    Disjoint (arc (visit a i z) l) (arc (visit a j z) l) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨t,ht,rfl⟩ ⟨u,hu,he⟩
  have e : ∃ k : ℤ, ((i-j:ℕ):ℝ)*a+t-u = k := by
    have hh : ((((i-j:ℕ):ℝ)*a+t-u : ℝ):T) = 0 := by
      rw [AddCircle.coe_sub,AddCircle.coe_add,← nsmul_eq_mul,AddCircle.coe_nsmul,
        sub_eq_zero]
      apply add_left_cancel (a := visit a j z)
      change visit a j z + ((i-j) • (a:T)+(t:T)) = _
      rw [← add_assoc,show visit a j z + (i-j) • (a:T) = visit a (i-j) (visit a j z) from rfl,← visit_add,show j+(i-j)=i by omega]
      exact he
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp hh
    exact ⟨k,by simpa using hk.symm⟩
  obtain ⟨k,hk⟩ := e
  have hs := h (i-j) (by omega) (by omega) k
  rw [show ((i-j:ℕ):ℝ)*a-k = u-t by linarith] at hs
  have h' : |u-t| < l := abs_lt.mpr
    ⟨by linarith [ht.2,hu.1],by linarith [ht.1,hu.2]⟩
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hi
  exact (mul_lt_mul_of_pos_left h' hq).not_ge (hl.trans hs)

theorem Spread.disjoint (h : Spread a q) (hl : q*l ≤ 3/5)
    (z : T) (hi : i < q) (hj : j < q) (hne : i ≠ j) :
    Disjoint (arc (visit a i z) l) (arc (visit a j z) l) := by
  rcases lt_or_gt_of_ne hne with h'|h'
  · exact (h.ordered hl z hj h').symm
  exact h.ordered hl z hi h'

def strip (a : ℝ) (z : T) (q : ℕ) (l : ℝ) :=
  ⋃ i ∈ Finset.range q, arc (visit a i z) l

theorem strip_meas (a : ℝ) (z : T) (q : ℕ) (hl : l ≤ 1) :
    MeasurableSet (strip a z q l) :=
  MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ arc_meas _ hl

theorem Spread.size (h : Spread a q) (hl : q*l ≤ 3/5)
    (hp : 0 ≤ l) (hu : l ≤ 1) (z : T) :
    volume.real (strip a z q l) = q*l := by
  let F (i : ℕ) := arc (visit a i z) l
  have hd : PairwiseDisjoint (↑(Finset.range q)) F := by
    intro i hi j hj he
    exact h.disjoint hl z (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) he
  change volume.real (⋃ i ∈ Finset.range q, F i) = _
  rw [measureReal_biUnion_finset hd (fun _ _ ↦ arc_meas _ hu)]
  simp only [F,arc_size _ hp hu,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeOverlap -/

/-! # Complementary gaps at two lengths -/

section

open MeasureTheory Filter Set Mixing

namespace LightMixing.Exchange

noncomputable section

variable {z w : T} {a l k t : ℝ} {n q : ℕ}

theorem overlap (h₁ : 0 < t) (hu : t ≤ 1) (h₂ : l/2+t ≤ l) (h₃ : k-l/2+t ≤ l)
    (h : z+((l/2:ℝ):T) ∈ arc w k) :
    t ≤ volume.real (arc z l ∩ arc w l) := by
  obtain ⟨s,hs,e⟩ := h
  rcases le_total s (l/2) with he|he
  · rw [← arc_size (z+((l/2:ℝ):T)) h₁.le hu]
    apply measureReal_mono _ (measure_ne_top _ _)
    apply Set.subset_inter
    · exact arc_inside (by linarith) h₂
    rw [e]
    exact arc_inside hs.1 (by linarith)
  have hh : z = w+((s-l/2:ℝ):T) := by
    rw [AddCircle.coe_sub,← add_sub_assoc,← e,add_sub_cancel_right]
  rw [← arc_size z h₁.le hu]
  apply measureReal_mono _ (measure_ne_top _ _)
  refine Set.subset_inter (arc_mono (by linarith)) ?_
  rw [hh]
  exact arc_inside (sub_nonneg.mpr he) (by linarith [hs.2])

theorem Spread.overlap_bound (h : Spread a q) (hn : n ≤ q) (h₀ : l ≤ 1)
    (h₁ : 0 < t) (hu : t ≤ 1) (h₂ : l/2+t ≤ l) (h₃ : k-l/2+t ≤ l)
    (h₄ : l ≤ k) (h₅ : q*k ≤ 3/5)
    (hc : ∀ y, y ∈ strip a z n k ∪ strip a w n k) :
    ((q:ℝ)-n)*t ≤ volume.real (strip a z q l ∩ strip a w q l) := by
  let F (i : ℕ) := arc (visit a i z) l ∩ strip a w q l
  let s := Finset.Ico n q
  have hs (i : ℕ) (hi : i ∈ s) : t ≤ volume.real (F i) := by
    obtain ⟨hin,hiq⟩ := Finset.mem_Ico.mp hi
    let y := visit a i z + ((l/2:ℝ):T)
    have hyp : y ∈ arc (visit a i z) k := ⟨l/2,⟨by linarith,by
      have hh := h₁
      linarith⟩,rfl⟩
    rcases hc y with hj|hj
    · obtain ⟨j,hj,hy⟩ := mem_iUnion₂.mp hj
      have hjn := Finset.mem_range.mp hj
      exact False.elim (Set.disjoint_left.mp (h.ordered h₅ z hiq (by omega : j < i)) hyp hy)
    obtain ⟨j,hj,hy⟩ := mem_iUnion₂.mp hj
    have hjq := lt_of_lt_of_le (Finset.mem_range.mp hj) hn
    refine (overlap (z := visit a i z) (w := visit a j w) h₁ hu h₂ h₃ hy).trans (measureReal_mono ?_ (measure_ne_top _ _))
    exact fun x hx ↦ ⟨hx.1,mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hjq,hx.2⟩⟩
  have hd : PairwiseDisjoint (↑s) F := by
    intro i hi j hj he
    exact (h.disjoint ((mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg q)).trans h₅) z
      (Finset.mem_Ico.mp hi).2 (Finset.mem_Ico.mp hj).2 he).mono
      inter_subset_left inter_subset_left
  have hb : (⋃ i ∈ s, F i) ⊆ strip a z q l ∩ strip a w q l := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    exact ⟨mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2,hx.1⟩,hx.2⟩
  have hm := measureReal_mono (μ := volume) hb (measure_ne_top _ _)
  rw [measureReal_biUnion_finset hd (fun _ _ ↦ (arc_meas _ h₀).inter (strip_meas _ _ _ h₀))] at hm
  have hl := (Finset.sum_le_sum hs).trans hm
  simpa only [Finset.sum_const,nsmul_eq_mul,s,Nat.card_Ico,Nat.cast_sub hn] using hl

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeGaps -/

/-! # Two marked points leave gaps carrying more than half the circle -/

section

open MeasureTheory Filter Set Mixing

namespace LightMixing.Exchange

noncomputable section

structure Gap (a b : ℝ) where
  n : ℕ
  x : T
  l : ℝ
  pos : 0 < l
  small : l ≤ 1
  large : 501/1000 ≤ n*l
  safe : ∀ i, i < n → (0:T) ∉ arc (visit a i x) l ∧ (b:T) ∉ arc (visit a i x) l
  apart : ∀ i j, i < n → j < n → i ≠ j →
    Disjoint (arc (visit a i x) l) (arc (visit a j x) l)

theorem gap_of_hole {a b : ℝ} {q n : ℕ} {l : ℝ} (h : Spread a q) (hn : n ≤ q)
    (hl : 0 < l) (hu : l ≤ 1) (hl' : q*l ≤ 3/5) (hb : 501/1000 ≤ n*l)
    {y : T} (hy : y ∉ strip a 0 n l ∪ strip a (-(b:T)) n l) :
    ∃ g : Gap a b, g.n = n := by
  have hh (w : T) (i : ℕ) (hi : i < n) (hw : w ∈ arc (visit a i (-y)) l) :
      y ∈ strip a (-w) n l := by
    obtain ⟨t,ht,rfl⟩ := hw
    refine mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi,t,ht,?_⟩
    simp only [visit]
    abel
  refine ⟨⟨n,-y,l,hl,hu,hb,fun i hi ↦ ?_,fun _ _ hi hj he ↦ h.disjoint hl' _
    (hi.trans_le hn) (hj.trans_le hn) he⟩,rfl⟩
  exact ⟨fun he ↦ hy (.inl (by simpa only [neg_zero] using hh 0 i hi he)),
    fun he ↦ hy (.inr (hh _ i hi he))⟩

set_option maxHeartbeats 700000 in
theorem gaps {a : ℝ} (ha : Irrational a) (b : ℝ) (N : ℕ) :
    ∃ g : Gap a b, N < g.n := by
  obtain ⟨q,hq,h⟩ := spread ha (2*N+100)
  let n := q-q/10
  have hn : n ≤ q := Nat.sub_le _ _
  have hn' : N < n := by unfold n; omega
  have hq' : (100:ℝ) < q := by exact_mod_cast (show 100 < q by omega)
  have hq₀ : (0:ℝ) < q := by linarith
  have hn₁ : 9*(q:ℝ) ≤ 10*n := by exact_mod_cast (show 9*q ≤ 10*n by unfold n; omega)
  have hn₂ : 100*(n:ℝ) ≤ 91*q := by exact_mod_cast (show 100*n ≤ 91*q by unfold n; omega)
  let l : ℝ := (501/1000)/q
  let k : ℝ := (57/100)/q
  let t : ℝ := (1/10)/q
  have hl : q*l = 501/1000 := mul_div_cancel₀ _ hq₀.ne'
  have hk : q*k = 57/100 := mul_div_cancel₀ _ hq₀.ne'
  have ht : q*t = 1/10 := mul_div_cancel₀ _ hq₀.ne'
  have hl₀ : 0 < l := by unfold l; positivity
  have hk₀ : 0 < k := by unfold k; positivity
  have ht₀ : 0 < t := by unfold t; positivity
  have hl₁ : l ≤ 1 := (div_le_iff₀ hq₀).mpr (by linarith)
  have hk₁ : k ≤ 1 := (div_le_iff₀ hq₀).mpr (by linarith)
  have ht₁ : t ≤ 1 := (div_le_iff₀ hq₀).mpr (by linarith)
  have hlk : l ≤ k := (mul_le_mul_iff_right₀ hq₀).mp (by linarith)
  by_cases h₁ : ∀ y, y ∈ strip a 0 q l ∪ strip a (-(b:T)) q l
  · by_cases h₂ : ∀ y, y ∈ strip a 0 n k ∪ strip a (-(b:T)) n k
    · have h₃ : l/2+t ≤ l := (mul_le_mul_iff_right₀ hq₀).mp (by linarith)
      have h₄ : k-l/2+t ≤ l := (mul_le_mul_iff_right₀ hq₀).mp (by linarith)
      have h₅ := h.overlap_bound hn hl₁ ht₀ ht₁ h₃ h₄ hlk (by linarith) h₂
      have he := measureReal_union_add_inter (μ := (volume : Measure T))
        (s := strip a 0 q l) (strip_meas a (-(b:T)) q hl₁)
      rw [Set.eq_univ_of_forall h₁,probReal_univ,h.size (by linarith) hl₀.le hl₁,
        h.size (by linarith) hl₀.le hl₁] at he
      linarith [mul_le_mul_of_nonneg_right hn₂ ht₀.le]
    obtain ⟨y,hy⟩ := not_forall.mp h₂
    obtain ⟨g,hg⟩ := gap_of_hole (b := b) h hn hk₀ hk₁ (by linarith)
      (by linarith [mul_le_mul_of_nonneg_right hn₁ hk₀.le]) hy
    exact ⟨g,hg.symm ▸ hn'⟩
  obtain ⟨y,hy⟩ := not_forall.mp h₁
  obtain ⟨g,hg⟩ := gap_of_hole (b := b) h le_rfl hl₀ hl₁ (by linarith) hl.ge hy
  exact ⟨g,by omega⟩

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeTwo -/

/-! # Two-level coordinates of a reversal exchange -/

section

open MeasureTheory Filter Set Mixing

namespace LightMixing.Exchange

noncomputable section

variable {S : Mixing.System Z ℝ}

structure Two (S : Mixing.System Z ℝ) where
  D : Tower S
  L : ℝ
  beta : ℝ
  pos : 0 < L
  roof : ∀ x, D.f x = if rep x < beta then 2 else 1
  coord : ∀ x u, u < D.f x → D.level u x = L*((u:ℝ)+rep x)

def twoShort {a b c : ℝ} {d : ℤ} (ha : 0 < a) (hb : 0 < b) (hac : a < c)
    (hd : d = 1 ∨ d = -1) (hr : reversal S d a b c) (hn : normalized S (a+b+c)) :
    Two S where
  D := shortTower ha hb hac hd hr hn
  L := b+c
  beta := a/(b+c)
  pos := by linarith
  roof := by
    intro x
    have hl : 0 < b+c := by linarith
    change shortRoof a (b+c) x = _
    rw [shortRoof,chart,zero_add,mul_comm]
    simp only [lt_div_iff₀ hl]
  coord := by
    intro x u hu
    change u < shortRoof a (b+c) x at hu
    change atLevel S d (chart 0 (b+c)) u x = _
    by_cases hz : u = 0
    · subst u
      simp [atLevel,chart,S.act_one]
    unfold shortRoof at hu
    split at hu
    next h =>
      have hx := chart_zero_mem (show 0 < b+c by linarith) x
      have hs : chart 0 (b+c) x ∈ Ico 0 (a+b+c) := ⟨hx.1,by linarith [hx.2]⟩
      rw [show u = 1 by omega,atLevel,Nat.cast_one,mul_one,hr _ hs,
        Interval.reverseThree,ite_eq_left h,chart]
      ring
    omega

namespace Two

variable (R : Two S)

theorem inj {x y : T} {i j : ℕ} (h : R.D.level i x = R.D.level j y)
    (hi : i < R.D.f x) (hj : j < R.D.f y) : i = j ∧ x = y := by
  rw [R.coord _ _ hi,R.coord _ _ hj] at h
  have he := mul_left_cancel₀ R.pos.ne' h
  have hij : i = j := by
    obtain ⟨hx,hx'⟩ := rep_mem x
    obtain ⟨hy,hy'⟩ := rep_mem y
    rcases lt_trichotomy i j with h|h|h
    · have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast h
      linarith
    · exact h
    have h' : (j:ℝ)+1 ≤ i := by exact_mod_cast h
    linarith
  subst j
  have hxy := add_left_cancel he
  exact ⟨rfl,(coe_rep x).symm.trans ((congrArg (fun t : ℝ ↦ (t:T)) hxy).trans (coe_rep y))⟩

theorem base_meas {A : Set T} (ha : MeasurableSet A) : MeasurableSet (R.D.z '' A) := by
  have hi : Function.Injective R.D.z := by
    intro x y h
    exact (R.inj (i := 0) (j := 0) (by rw [R.D.level_zero,R.D.level_zero,h])
      (R.D.pos _) (R.D.pos _)).2
  exact (R.D.mz.measurableEmbedding hi).measurableSet_image.mpr ha

end Two

namespace Gap

variable {a b : ℝ} (g : Gap a b)

theorem start (i : ℕ) : visit a i g.x ∈ arc (visit a i g.x) g.l :=
  ⟨0,⟨le_rfl,g.pos⟩,by rw [AddCircle.coe_zero,add_zero]⟩

theorem nowrap {i : ℕ} (hi : i < g.n) {t : ℝ} (ht : t ∈ Ico 0 g.l) :
    rep (visit a i g.x + (t:T)) = rep (visit a i g.x) + t := by
  let z := visit a i g.x
  have hz := rep_mem z
  have hu : rep z + t < 1 := by
    by_contra! h
    apply (g.safe i hi).1
    refine ⟨1-rep z,⟨by linarith [hz.2],by linarith [ht.2]⟩,?_⟩
    rw [AddCircle.coe_sub,coe_rep,show (((1:ℝ)):T) = 0 by simp]
    change 0 = z+(0-z)
    abel
  rw [show rep (visit a i g.x + (t:T)) = Int.fract (rep z + t) by
    rw [← rep_coe,AddCircle.coe_add,coe_rep]]
  exact Int.fract_eq_self.mpr ⟨add_nonneg hz.1 ht.1,hu⟩

theorem cut {i : ℕ} (hi : i < g.n) {y : T} (hy : y ∈ arc (visit a i g.x) g.l) :
    rep y < b ↔ rep (visit a i g.x) < b := by
  obtain ⟨t,ht,rfl⟩ := hy
  rw [g.nowrap hi ht]
  constructor
  · intro h; linarith [ht.1]
  intro h
  by_contra! hn
  apply (g.safe i hi).2
  refine ⟨b-rep (visit a i g.x),⟨by linarith,by linarith [ht.2]⟩,?_⟩
  rw [AddCircle.coe_sub,coe_rep]
  abel

end Gap
end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeStack -/

/-! # Fine disjoint levels generated by a single interval -/

section

open MeasureTheory Filter Set Mixing

namespace LightMixing.Exchange

noncomputable section

variable {S : Mixing.System Z ℝ}

structure Stack (S : Mixing.System Z ℝ) where
  index : Finset (ℕ × ℕ)
  B : Set ℝ
  meas : MeasurableSet B
  w : ℕ × ℕ → ℤ
  small : ℝ
  width : 0 < small
  sep : PairwiseDisjoint (↑index) (fun i ↦ S.act (time (w i)) ⁻¹' B)
  near : ∀ i ∈ index, ∀ x ∈ S.act (time (w i)) ⁻¹' B, ∀ y ∈ S.act (time (w i)) ⁻¹' B,
    dist x y < small

namespace Stack

variable (P : Stack S)

def block (i : ℕ × ℕ) := S.act (time (P.w i)) ⁻¹' P.B
def cover := ⋃ i ∈ P.index, P.block i

theorem block_meas (i) : MeasurableSet (P.block i) := (S.preserves _).measurable P.meas

theorem cover_meas : MeasurableSet P.cover :=
  MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ P.block_meas i

end Stack

namespace Two

variable (R : Two S) (g : Gap R.D.a R.beta)

def index := ((Finset.range g.n) ×ˢ (Finset.range R.D.m)).filter fun i ↦
  i.2 < R.D.f (visit R.D.a i.1 g.x)

def B := R.D.z '' arc g.x g.l

def w (i : ℕ × ℕ) : ℤ := -(R.D.d*i.2+R.D.d*(height R.D.a R.D.f i.1 g.x : ℤ))

theorem index_iff (i : ℕ × ℕ) : i ∈ R.index g ↔
    i.1 < g.n ∧ i.2 < R.D.f (visit R.D.a i.1 g.x) := by
  simp only [index,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,h.2.trans_le (R.D.le _)⟩,h.2⟩⟩

theorem same {i : ℕ} (hi : i < g.n) {x : T}
    (hx : x ∈ arc (visit R.D.a i g.x) g.l) :
    R.D.f x = R.D.f (visit R.D.a i g.x) := by
  simp only [R.roof,g.cut hi hx]

theorem constant_height {m : ℕ} (hm : m ≤ g.n)
    {x : T} (hx : x ∈ arc g.x g.l) :
    height R.D.a R.D.f m x = height R.D.a R.D.f m g.x := by
  apply Finset.sum_congr rfl
  intro i hi
  apply R.same g ((Finset.mem_range.mp hi).trans_le hm)
  obtain ⟨t,ht,rfl⟩ := hx
  exact ⟨t,ht,add_right_comm _ _ _⟩

theorem block_iff {i : ℕ × ℕ} (hi : i ∈ R.index g) (y : ℝ) :
    y ∈ S.act (time (R.w g i)) ⁻¹' R.B g ↔
      ∃ x ∈ arc (visit R.D.a i.1 g.x) g.l, R.D.level i.2 x = y := by
  have hh := (R.index_iff g i).mp hi
  have he {t : ℝ} (ht : t ∈ Ico 0 g.l) :
      R.D.level i.2 (visit R.D.a i.1 g.x + (t:T)) =
      S.act (time (-(R.w g i))) (R.D.z (g.x+(t:T))) := by
    have h := R.D.level_height i.1 (g.x+(t:T))
    rw [R.constant_height g hh.1.le (x := g.x+(t:T)) ⟨t,ht,rfl⟩] at h
    rw [show visit R.D.a i.1 (g.x+(t:T)) = visit R.D.a i.1 g.x + (t:T) from
      add_right_comm _ _ _] at h
    rw [w,neg_neg,Tower.act_add]
    exact congrArg (S.act (time (R.D.d*i.2))) h.symm
  constructor
  · rintro ⟨x,⟨t,ht,rfl⟩,hx⟩
    refine ⟨_,⟨t,ht,rfl⟩,?_⟩
    rw [he ht,hx,← Tower.act_add,neg_add_cancel,act_zero]
  rintro ⟨x,⟨t,ht,rfl⟩,rfl⟩
  refine ⟨_,⟨t,ht,rfl⟩,?_⟩
  rw [he ht,← Tower.act_add,add_neg_cancel,act_zero]

theorem valid {i : ℕ × ℕ} (hi : i ∈ R.index g) {x : T}
    (hx : x ∈ arc (visit R.D.a i.1 g.x) g.l) : i.2 < R.D.f x := by
  obtain ⟨hi₁,hi₂⟩ := (R.index_iff g i).mp hi
  rw [R.same g hi₁ hx]
  exact hi₂

def stack : Stack S where
  index := R.index g
  B := R.B g
  meas := R.base_meas (arc_meas _ g.small)
  w := R.w g
  small := R.L*g.l
  width := mul_pos R.pos g.pos
  sep := by
    intro i hi j hj h
    apply Set.disjoint_left.mpr
    intro y hy hy'
    obtain ⟨x,hx,h₁⟩ := (R.block_iff g hi y).mp hy
    obtain ⟨z,hz,h₂⟩ := (R.block_iff g hj y).mp hy'
    obtain ⟨he,rfl⟩ := R.inj (h₁.trans h₂.symm) (R.valid g hi hx) (R.valid g hj hz)
    by_cases hh : i.1 = j.1
    · exact h (Prod.ext hh he)
    exact Set.disjoint_left.mp
      (g.apart _ _ ((R.index_iff g i).mp hi).1 ((R.index_iff g j).mp hj).1 hh) hx hz
  near := by
    intro i hi x hx y hy
    have him := ((R.index_iff g i).mp hi).1
    obtain ⟨u,hu,rfl⟩ := (R.block_iff g hi x).mp hx
    obtain ⟨v,hv,rfl⟩ := (R.block_iff g hi y).mp hy
    rw [Real.dist_eq,R.coord _ _ (R.valid g hi hu),R.coord _ _ (R.valid g hi hv),
      ← mul_sub,abs_mul,abs_of_pos R.pos]
    apply mul_lt_mul_of_pos_left _ R.pos
    obtain ⟨t,ht,rfl⟩ := hu
    obtain ⟨s,hs,rfl⟩ := hv
    rw [g.nowrap him ht,g.nowrap him hs]
    exact abs_lt.mpr ⟨by linarith [ht.1,hs.2],by linarith [ht.2,hs.1]⟩

theorem on_level (u : ℕ) (x : T) (hu : u < R.D.f x) :
    R.D.level u x ∈ (R.stack g).cover ↔ x ∈ strip R.D.a g.x g.n g.l := by
  constructor
  · intro h
    obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp h
    obtain ⟨z,hz,h⟩ := (R.block_iff g hi _).mp hy
    obtain ⟨_,rfl⟩ := R.inj h (R.valid g hi hz) hu
    exact mem_iUnion₂.mpr ⟨i.1,Finset.mem_range.mpr ((R.index_iff g i).mp hi).1,hz⟩
  intro h
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp h
  have hh := Finset.mem_range.mp hi
  have hmem : (i,u) ∈ R.index g :=
    (R.index_iff g _).mpr ⟨hh,by rw [← R.same g hh hx]; exact hu⟩
  exact mem_iUnion₂.mpr ⟨(i,u),hmem,(R.block_iff g hmem _).mpr ⟨x,hx,rfl⟩⟩

end Two
end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeHalf -/

/-! # Interval stacks of limiting mass strictly above one half -/

section

open MeasureTheory Filter Set Mixing
open scoped symmDiff Topology

namespace LightMixing.Exchange

noncomputable section

variable {a b : ℝ}

namespace Gap

variable (g : Gap a b)

def blocks := strip a g.x g.n g.l

theorem measurable : MeasurableSet g.blocks := strip_meas _ _ _ g.small

theorem mass : volume.real g.blocks = g.n*g.l := by
  let F (i : ℕ) := arc (visit a i g.x) g.l
  have hd : PairwiseDisjoint (↑(Finset.range g.n)) F := by
    intro i hi j hj he
    exact g.apart i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) he
  change volume.real (⋃ i ∈ Finset.range g.n, F i) = _
  rw [measureReal_biUnion_finset hd (fun _ _ ↦ arc_meas _ g.small)]
  simp only [F,arc_size _ g.pos.le g.small,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem stable : volume.real ((((fun x : T ↦ x+(a:T)) ⁻¹' g.blocks) ∆ g.blocks)) ≤ 2*g.l := by
  let R (x : T) := x+(a:T)
  let F (i : ℕ) := arc (visit a i g.x) g.l
  have he (y : T) (i : ℕ) : R y ∈ F (i+1) ↔ y ∈ F i := by
    have h : visit a (i+1) g.x = visit a i g.x + (a:T) := by simp [visit,add_smul,add_assoc]
    constructor
    · rintro ⟨t,ht,hh⟩
      rw [h,add_right_comm] at hh
      exact ⟨t,ht,add_right_cancel hh⟩
    rintro ⟨t,ht,rfl⟩
    exact ⟨t,ht,by rw [h,add_right_comm]⟩
  have hs : (R ⁻¹' g.blocks) ∆ g.blocks ⊆ (R ⁻¹' F 0) ∪ (R ⁻¹' F g.n) := by
    intro y hy
    rcases Set.mem_symmDiff.mp hy with hy|hy
    · obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp hy.1
      cases i with
      | zero => exact Or.inl hi'
      | succ i =>
        have hi₀ := Finset.mem_range.mp hi
        exact False.elim (hy.2 (mem_iUnion₂.mpr
          ⟨i,Finset.mem_range.mpr (by omega),(he _ i).mp hi'⟩))
    obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp hy.1
    have hi₀ := Finset.mem_range.mp hi
    have h := (he y i).mpr hi'
    have hi₁ : i+1 = g.n := by
      by_contra hne
      exact hy.2 (mem_iUnion₂.mpr ⟨i+1,Finset.mem_range.mpr (by omega),h⟩)
    rw [hi₁] at h
    exact Or.inr h
  refine (measureReal_mono hs (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  have hh (i : ℕ) : volume.real (R ⁻¹' F i) = g.l :=
    ((rot_preserving _).measureReal_preimage (arc_meas _ g.small).nullMeasurableSet).trans
      (arc_size _ g.pos.le g.small)
  rw [hh,hh,two_mul]

theorem vanishes {p : Ultrafilter ℕ} {r : ℕ → Gap a b}
    (hr : Tendsto (fun n ↦ (r n).n) (p : Filter ℕ) atTop) :
    Tendsto (fun n ↦ (r n).l) (p : Filter ℕ) (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun n ↦ (r n).pos.le) _
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hr))
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with n hn
  have h : 0 < ((r n).n:ℝ) := by exact_mod_cast hn
  rw [Function.comp_apply,le_div_iff₀ h,mul_comm,← (r n).mass]
  exact measureReal_le_one

end Gap

variable {S : Mixing.System Z ℝ}

structure Large (S : Mixing.System Z ℝ) where
  p : Ultrafilter ℕ
  P : ℕ → Stack S
  c : ℝ
  pos : 1/2 < c
  fine : Tendsto (fun n ↦ (P n).small) (p : Filter ℕ) (𝓝 0)
  weak : ∀ A, MeasurableSet A → Tendsto (fun n ↦ S.measure.real ((P n).cover ∩ A))
    (p : Filter ℕ) (𝓝 (c*S.measure.real A))

theorem Two.large (R : Two S) (ha : Irrational R.D.a) : Nonempty (Large S) := by
  choose r hr using gaps ha R.beta
  let p : Ultrafilter ℕ := Ultrafilter.of atTop
  have hp : (p : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hn : Tendsto (fun n ↦ (r n).n) (p : Filter ℕ) atTop :=
    (tendsto_atTop_mono (fun n ↦ (hr n).le) tendsto_id).mono_left hp
  have ht := Gap.vanishes hn
  have hs := ht.const_mul 2
  rw [mul_zero] at hs
  obtain ⟨c,_,hc⟩ := weak_events p (rot_ergodic ha)
    (fun n ↦ (r n).blocks) (fun n ↦ (r n).measurable)
    (squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ (r n).stable) hs)
  have hm := hc univ MeasurableSet.univ
  simp only [inter_univ,probReal_univ,mul_one,Gap.mass] at hm
  have hp' : 501/1000 ≤ c := ge_of_tendsto hm (Eventually.of_forall (fun n ↦ (r n).large))
  refine ⟨⟨p,fun n ↦ R.stack (r n),c,by linarith,?_,?_⟩⟩
  · have h := ht.const_mul R.L
    rw [mul_zero] at h
    exact h
  intro A hA
  have he (n u : ℕ) : R.D.cell u ((R.stack (r n)).cover ∩ A) =
      (r n).blocks ∩ R.D.cell u A := by
    ext x
    change u < R.D.f x ∧ R.D.level u x ∈ (R.stack (r n)).cover ∩ A ↔
      x ∈ (r n).blocks ∧ u < R.D.f x ∧ R.D.level u x ∈ A
    by_cases h : u < R.D.f x
    · rw [mem_inter_iff,R.on_level _ _ _ h]
      simp only [h,true_and,Gap.blocks]
    simp [h]
  have h := (tendsto_finsetSum (Finset.range R.D.m)
    (fun u _ ↦ hc _ (R.D.cell_meas hA u))).const_mul R.D.c
  rw [← Finset.mul_sum,mul_left_comm,← R.D.law _ hA] at h
  apply h.congr
  intro n
  rw [R.D.law _ ((R.stack (r n)).cover_meas.inter hA)]
  simp only [he]

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeSeparate -/

/-! # Separate invariance under a nonzero shift implies independence -/

section

open MeasureTheory Filter Set Mixing

namespace LightMixing.Exchange

noncomputable section

variable {R V : Mixing.System Z ℝ} {μ : Measure (ℝ × ℝ)}

theorem pre_sum (R : Mixing.System Z ℝ) (A : Set ℝ) (k l : ℤ) :
    R.act (time l) ⁻¹' (R.act (time k) ⁻¹' A) = R.act (time (k+l)) ⁻¹' A := by
  ext x
  rw [mem_preimage,mem_preimage,mem_preimage,Tower.act_add]

theorem all_powers (B : Set ℝ) (k : ℤ)
    (h : ∀ A : Set ℝ, MeasurableSet A →
      μ (A ×ˢ B) = μ ((R.act (time k) ⁻¹' A) ×ˢ B)) (n : ℤ)
    {A : Set ℝ} (ha : MeasurableSet A) :
    μ ((R.act (time (k*n)) ⁻¹' A) ×ˢ B) = μ (A ×ˢ B) := by
  have hn (m : ℕ) (C : Set ℝ) (hc : MeasurableSet C) :
      μ ((R.act (time (k*m)) ⁻¹' C) ×ˢ B) = μ (C ×ˢ B) := by
    induction m with
    | zero => simp only [Nat.cast_zero,mul_zero,show time 0 = 1 from rfl,R.act_one,preimage_id]
    | succ m ih =>
      rw [Nat.cast_succ,mul_add,mul_one,← pre_sum,← h _ ((R.preserves _).measurable hc),ih]
  rcases Int.eq_nat_or_neg n with ⟨m,rfl|rfl⟩
  · exact hn m _ ha
  rw [← hn m _ ((R.preserves _).measurable ha),pre_sum,mul_neg,neg_add_cancel,
    show time 0 = 1 from rfl,R.act_one,preimage_id]

theorem independent (h : IsJoining R V μ)
    (hm : IsMildlyMixing R.koopmanZeroRep)
    {i j : ℤ} (hij : i ≠ j)
    (hs : ∀ {A B : Set ℝ}, MeasurableSet A → MeasurableSet B →
      μ.real (A ×ˢ B) = μ.real ((R.act (time i) ⁻¹' A) ×ˢ (V.act (time j) ⁻¹' B))) :
    μ = R.measure.prod V.measure := by
  have := h.probability
  let k := i-j
  have hk : k ≠ 0 := sub_ne_zero.mpr hij
  apply Measure.ext_prod
  intro A B ha hb
  have hi (C : Set ℝ) (hc : MeasurableSet C) :
      μ (C ×ˢ B) = μ ((R.act (time k) ⁻¹' C) ×ˢ B) := by
    have h₀ := (h.invariant (time j)).measureReal_preimage
      ((((R.preserves (time k)).measurable hc).prod hb).nullMeasurableSet)
    have h₁ : R.prodAct V (time j) ⁻¹' ((R.act (time k) ⁻¹' C) ×ˢ B) =
        (R.act (time i) ⁻¹' C) ×ˢ (V.act (time j) ⁻¹' B) := by
      ext z
      simp only [Mixing.System.prodAct,Prod.map,mem_preimage,mem_prod,← Tower.act_add,
        show k+j = i from sub_add_cancel _ _]
    rw [h₁] at h₀
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      ((hs hc hb).trans h₀)
  let D := (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' B
  let ν := (μ.restrict D).fst
  have hle : ν ≤ R.measure :=
    (Measure.fst_mono Measure.restrict_le_self).trans (show μ.fst = R.measure from h.fst.map_eq).le
  have hinv (g : Z) : MeasurePreserving ((power R k).act g) ν ν := by
    refine ⟨((power R k).preserves g).measurable,?_⟩
    apply Measure.ext
    intro C hc
    rw [Measure.map_apply ((power R k).preserves g).measurable hc]
    unfold ν
    rw [Measure.fst_apply (((power R k).preserves g).measurable hc),Measure.fst_apply hc,
      Measure.restrict_apply (measurable_fst (((power R k).preserves g).measurable hc)),
      Measure.restrict_apply (measurable_fst hc)]
    exact all_powers B k hi g.toAdd hc
  have he := Mixing.System.eq_smul_of_invariant_absolutelyContinuous
    (total hm hk) ν hinv (Measure.absolutelyContinuous_of_le hle)
  have hi' := congrArg (fun m : Measure ℝ ↦ m A) he
  unfold ν at hi'
  rw [Measure.fst_apply ha,Measure.fst_univ,Measure.restrict_apply_univ,
    Measure.restrict_apply (measurable_fst ha),Measure.smul_apply,smul_eq_mul,mul_comm] at hi'
  rw [Measure.prod_prod,← h.snd.measure_preimage hb.nullMeasurableSet]
  exact hi'

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeTrigger -/

/-! # A mismatch of tower labels in every ergodic joining -/

section

open MeasureTheory Filter Set Mixing
open scoped Topology symmDiff

namespace LightMixing.Exchange

noncomputable section

variable {S : Mixing.System Z ℝ} {μ : Measure (ℝ × ℝ)} {p : Ultrafilter ℕ} {r : ℕ → Return}

namespace Return

def opposite (S : Mixing.System Z ℝ) (t : Return) :=
  t.tag ∘ S.act (time (-(t.N+t.N)))

def last (S : Mixing.System Z ℝ) (t : Return) (b : Label) :=
  t.opposite S ⁻¹' {b}

theorem opposite_meas (S : Mixing.System Z ℝ) (t : Return) : Measurable (t.opposite S) :=
  t.tag_meas.comp (S.preserves _).measurable

theorem last_meas (S : Mixing.System Z ℝ) (t : Return) (b : Label) :
    MeasurableSet (t.last S b) := t.opposite_meas S (measurableSet_singleton _)

end Return

theorem exists_pos_term {s : Finset Label} {f : Label → ℝ} (h : 0 < ∑ i ∈ s, f i) :
    ∃ i ∈ s, 0 < f i := by
  by_contra! hn
  exact h.not_ge (Finset.sum_nonpos hn)

def allowed := indices.filter fun b ↦ b.2-b.1 ≠ -2

namespace Five

variable (H : Five S) (hr : Tendsto (fun n ↦ (r n).q) (p : Filter ℕ) atTop)
    (h : IsJoining S (inverse S) μ) (he : h.system.IsErgodic)

include H hr h in
theorem joint (b d : Label) :
    Stable h.system p (fun n ↦ (r n).event b ×ˢ (r n).last S d) := by
  refine stable_prod h (fun n ↦ (r n).meas b) (fun n ↦ (r n).last_meas S d) (H.stable hr b) ?_
  exact (Stable.inverse (H.stable hr d) (fun n ↦ (r n).meas d)).shift
    (fun n ↦ (r n).meas d) (fun n ↦ (r n).N+(r n).N)

include H hr h he in
theorem trigger :
    ∃ b d : Label, b.2-b.1 = 2 ∧ d.2-d.1 ≠ -2 ∧
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun n ↦ μ.real ((r n).event b ×ˢ (r n).last S d))
        (p : Filter ℕ) (𝓝 c) := by
  have := h.probability
  obtain ⟨w,hw,_,_,hbias,_⟩ := H.biased_triple hr
  obtain ⟨b,hb,hpos⟩ := exists_pos_term (lt_of_lt_of_le
    (by norm_num : (0:ℝ) < 1/19) hbias)
  have ht := H.lifts_weights hw b
  let E (n : ℕ) (d : Label) := (r n).event b ×ˢ (r n).last S d
  have hw' (d : Label) : ∃ c : ℝ,
      Tendsto (fun n ↦ μ.real (E n d)) (p : Filter ℕ) (𝓝 c) := by
    obtain ⟨c,_,hc⟩ := weak_events p (generator_ergodic he) (fun n ↦ E n d)
      (fun n ↦ ((r n).meas b).prod ((r n).last_meas S d)) (H.joint hr h b d)
    have hh := hc univ MeasurableSet.univ
    simp only [inter_univ,probReal_univ,mul_one] at hh
    exact ⟨c,hh⟩
  choose v hv using hw'
  have hsum := tendsto_finsetSum allowed (fun d _ ↦ hv d)
  have ht' : Tendsto (fun n ↦ S.measure.real ((r n).event b)) (p : Filter ℕ)
      (𝓝 (∑ d ∈ allowed, v d)) := by
    apply hsum.congr
    intro n
    let f := (r n).opposite S ∘ (Prod.snd : ℝ × ℝ → ℝ)
    have hf : Measurable f := ((r n).opposite_meas S).comp measurable_snd
    have hi (x : ℝ × ℝ) : f x ∈ allowed :=
      Finset.mem_filter.mpr ⟨in_indices _ _,(r n).not_down_two _⟩
    rw [← h.fst.measureReal_preimage ((r n).meas b).nullMeasurableSet,
      partition_sum allowed f hf hi _ (measurable_fst ((r n).meas b))]
    apply Finset.sum_congr rfl
    intro d _
    rw [inter_comm]
    rfl
  obtain ⟨d,hd,hp⟩ := exists_pos_term
    ((tendsto_nhds_unique ht ht') ▸ hpos : 0 < ∑ d ∈ allowed, v d)
  exact ⟨b,d,(Finset.mem_filter.mp hb).2,(Finset.mem_filter.mp hd).2,v d,hp,hv d⟩

include H hr h he in
theorem ergodic_product : μ = S.measure.prod (inverse S).measure := by
  obtain ⟨b,d,hb,hd,c,hc,ht⟩ := H.trigger hr h he
  obtain ⟨h₁,h₂⟩ := H.test hr b
  obtain ⟨h₃,h₄⟩ := Tests.reverse (fun n ↦ (r n).meas d) (H.test hr d).1 (H.test hr d).2
  have hf (n) := (r n).meas b
  have hg (n) := (r n).last_meas S d
  have hs := H.joint hr h b d
  by_cases e : -b.1 = -d.2
  · refine independent h H.mild (i := -(b.1+b.2)) (j := -(d.1+d.2)) (by omega) ?_
    exact fun ha hb ↦ extra_shift h he hf hg hs hc ht h₂ h₄ ha hb
  exact independent h H.mild e (fun ha hb ↦ extra_shift h he hf hg hs hc ht h₁ h₃ ha hb)

end Five
end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeInverse -/

/-! # The five-interval exchange is disjoint from its inverse -/

section

open MeasureTheory Filter Set Mixing

namespace LightMixing.Exchange

noncomputable section

local instance : Countable Z := Multiplicative.toAdd.injective.countable

variable {S : Mixing.System Z ℝ}

theorem inverse_ergodic (h : S.IsErgodic) : (inverse S).IsErgodic := by
  intro A ha hi
  apply h A ha
  intro g
  have hh := hi g⁻¹
  simpa only [inverse,inv_inv] using hh

theorem Five.disjoint_inverse (H : Five S) : Mixing.Disjoint S (inverse S) := by
  obtain ⟨r,hr⟩ := Return.sequence
  let p : Ultrafilter ℕ := Ultrafilter.of atTop
  have hp : (p : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hs := mild_ergodic H.mild
  exact disjoint_of_ergodic_joinings hs (inverse_ergodic hs)
    (fun _ h he ↦ H.ergodic_product (hr.mono_left hp) h he)

theorem Five.properties (H : Five S) :
    IsMildlyMixing S.koopmanZeroRep ∧ Conclusions S ∧ Mixing.Disjoint S (inverse S) :=
  ⟨H.mild,H.classes,H.disjoint_inverse⟩

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeMirror -/

/-! # Reflected independent draws from the conditional distribution -/

section

open MeasureTheory Filter Set Mixing ProbabilityTheory
open scoped ProbabilityTheory

namespace LightMixing.Exchange

noncomputable section

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {S : Mixing.System Z ℝ} {V : Mixing.System Z X} {μ : Measure (ℝ × X)}

structure Mirror (S : Mixing.System Z ℝ) where
  J : ℝ → ℝ
  mp : MeasurePreserving J S.measure S.measure
  inv : ∀ᵐ x ∂S.measure, J (J x) = x
  rev : ∀ g, ∀ᵐ x ∂S.measure, J (S.act g x) = S.act g⁻¹ (J x)

namespace Mirror

variable (R : Mirror S)

def shift (n : ℤ) : Mirror S where
  J := R.J ∘ S.act (time n)
  mp := R.mp.comp (S.preserves _)
  inv := by
    filter_upwards [(S.preserves (time n)).quasiMeasurePreserving.ae R.inv,
      (S.preserves (time n)).quasiMeasurePreserving.ae
        (R.mp.quasiMeasurePreserving.ae (R.rev (time n)))] with x hx he
    simp only [Function.comp_apply]
    rw [he,hx]
    exact (congrFun (S.act_mul _ _) x).symm.trans
      (by rw [inv_mul_cancel,S.act_one,id_eq])
  rev := by
    intro g
    filter_upwards [(S.preserves (time n)).quasiMeasurePreserving.ae (R.rev g)] with x hx
    have hh : S.act (time n) (S.act g x) = S.act g (S.act (time n) x) := by
      exact act_comm (S := S) n g.toAdd x
    simp only [Function.comp_apply,hh]
    exact hx

end Mirror

variable (h : IsJoining S V μ) (R : Mirror S)

def mirrorKernel := h.conditionalSecond ×ₖ h.conditionalSecond.comap R.J R.mp.measurable

instance mirrorMarkov : IsMarkovKernel (mirrorKernel h R) := by
  unfold mirrorKernel
  infer_instance

theorem mirrorJoining : IsJoining V (inverse V) (mirrorKernel h R ∘ₘ S.measure) := by
  let K := h.conditionalSecond
  let W := mirrorKernel h R
  have hw (x : ℝ) : W x = (K x).prod (K (R.J x)) := by
    rw [show W = K ×ₖ K.comap R.J R.mp.measurable from rfl,Kernel.prod_apply,Kernel.comap_apply]
  refine ⟨inferInstance,⟨measurable_fst,?_⟩,⟨measurable_snd,?_⟩,?_⟩
  · change (W ∘ₘ S.measure).map Prod.fst = V.measure
    rw [Measure.map_comp _ W measurable_fst,← h.conditionalSecond_barycenter]
    apply Measure.comp_congr
    filter_upwards with x
    rw [Kernel.map_apply _ measurable_fst,hw]
    exact Measure.fst_prod
  · change (W ∘ₘ S.measure).map Prod.snd = V.measure
    rw [Measure.map_comp _ W measurable_snd,← h.conditionalSecond_barycenter]
    calc
      _ = K ∘ₘ S.measure.map R.J := by
        rw [Measure.bind_map R.mp.aemeasurable K.aemeasurable]
        apply Measure.bind_congr_right
        filter_upwards with x
        rw [Kernel.map_apply _ measurable_snd,hw]
        exact Measure.snd_prod
      _ = _ := by rw [R.mp.map_eq]
  intro g
  let t := V.prodAct (inverse V) g
  have ht : Measurable t :=
    (V.preserves g).measurable.prodMap (V.preserves g⁻¹).measurable
  change MeasurePreserving t (W ∘ₘ S.measure) (W ∘ₘ S.measure)
  refine ⟨ht,?_⟩
  rw [Measure.map_comp _ W ht]
  calc
    _ = W ∘ₘ S.measure.map (S.act g) := by
      rw [Measure.bind_map (S.preserves g).aemeasurable W.aemeasurable]
      apply Measure.bind_congr_right
      filter_upwards [h.conditionalSecond_equivariant g,
        R.mp.quasiMeasurePreserving.ae (h.conditionalSecond_equivariant g⁻¹),R.rev g]
        with x hx hy hr
      change (K x).map (V.act g) = _ at hx
      change (K (R.J x)).map (V.act g⁻¹) = _ at hy
      rw [Kernel.map_apply _ ht,hw,hw,hr]
      exact (Measure.map_prod_map _ _ (V.preserves g).measurable
        (V.preserves g⁻¹).measurable).symm.trans (by rw [hx,hy])
    _ = _ := by rw [(S.preserves g).map_eq]

theorem mirror_mean (hd : Mixing.Disjoint V (inverse V)) {A : Set X} (ha : MeasurableSet A) :
    (∫ x, (h.conditionalSecond x).real A * (h.conditionalSecond (R.J x)).real A ∂S.measure) =
      (V.measure.real A)^2 := by
  let W := mirrorKernel h R
  have hh := congrArg (fun m : Measure (X × X) ↦ m.real (A ×ˢ A))
    (hd _ (mirrorJoining h R))
  change (((W ∘ₘ S.measure) (A ×ˢ A)).toReal) = ((V.measure.prod V.measure) (A ×ˢ A)).toReal at hh
  rw [Measure.prod_prod,ENNReal.toReal_mul,Measure.bind_apply (ha.prod ha) W.aemeasurable,
    ← integral_toReal (W.measurable_coe (ha.prod ha)).aemeasurable
      (Eventually.of_forall fun _ ↦ measure_lt_top _ _)] at hh
  rw [pow_two,Measure.real,← hh]
  apply integral_congr_ae
  filter_upwards with x
  rw [show W = mirrorKernel h R from rfl,mirrorKernel,Kernel.prod_apply,Kernel.comap_apply,
    Measure.prod_prod,ENNReal.toReal_mul]
  rfl

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeReflection -/

/-! # Reflection reverses the three-interval exchange modulo endpoints -/

section

open MeasureTheory Filter Set Mixing

namespace LightMixing.Exchange

noncomputable section

variable {S : Mixing.System Z ℝ} {L a b c : ℝ}

theorem normalized.no_point (h : normalized S L) (a : ℝ) :
    ∀ᵐ x ∂S.measure, x ≠ a := by
  suffices S.measure {a} = 0 from measure_eq_zero_iff_ae_notMem.mp this
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  rw [h _ (measurableSet_singleton a),Measure.real,
    measure_mono_null inter_subset_right Real.volume_singleton,ENNReal.toReal_zero,mul_zero]

theorem normalized.reflect (h : normalized S L) :
    MeasurePreserving (fun x ↦ L-x) S.measure S.measure := by
  let J : ℝ → ℝ := fun x ↦ L-x
  have hp : MeasurePreserving J volume volume := by
    have he : J = (fun z ↦ L+z) ∘ Neg.neg := by funext x; rw [Function.comp_apply,← sub_eq_add_neg]
    rw [he]
    exact (measurePreserving_add_left volume L).comp (Measure.measurePreserving_neg volume)
  refine ⟨hp.measurable,?_⟩
  apply Measure.ext
  intro A ha
  rw [Measure.map_apply hp.measurable ha]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change S.measure.real (J ⁻¹' A) = S.measure.real A
  rw [h _ (hp.measurable ha),h A ha]
  have he : J ⁻¹' (Ico 0 L ∩ A) = Ioc 0 L ∩ (J ⁻¹' A) := by
    ext x
    simp only [J,mem_preimage,mem_inter_iff,mem_Ico,mem_Ioc]
    apply and_congr_left'
    constructor <;> rintro ⟨hx,hy⟩ <;> constructor <;> linarith
  rw [← hp.measureReal_preimage (measurableSet_Ico.inter ha).nullMeasurableSet,he]
  exact congrArg _ (measureReal_congr (EventuallyEqSet.inter Ico_ae_eq_Ioc EventuallyEq.rfl))

theorem reflected_step (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hn : normalized S (a+b+c)) (hr : reversal S 1 a b c) :
    ∀ᵐ x ∂S.measure, a+b+c-S.act (time 1) x = S.act (time (-1)) (a+b+c-x) := by
  filter_upwards [hn.ae,hn.no_point 0,hn.no_point a,hn.no_point (a+b)]
    with x hx h₁ h₂ h₃
  have hx' : a+b+c-x ∈ Ico 0 (c+b+a) := by
    obtain ⟨hl,hu⟩ := hx
    exact ⟨by linarith,by linarith [hl.lt_of_ne h₁.symm]⟩
  rw [hr x hx,reverse_inverse ha hb hc hr _ hx',Interval.reverseThree,Interval.reverseThree]
  split_ifs <;> first | linarith | (exfalso; apply h₂; linarith) | (exfalso; apply h₃; linarith)

theorem mirror_all (J : ℝ → ℝ)
    (h : ∀ᵐ x ∂S.measure, J (S.act (time 1) x) = S.act (time (-1)) (J x)) (g : Z) :
    ∀ᵐ x ∂S.measure, J (S.act g x) = S.act g⁻¹ (J x) := by
  have hh (n : ℕ) : ∀ᵐ x ∂S.measure, J (S.act (time n) x) = S.act (time (-(n:ℤ))) (J x) := by
    induction n with
    | zero =>
      filter_upwards with x
      rw [Nat.cast_zero,neg_zero,act_zero,act_zero]
    | succ n ih =>
      filter_upwards [ih,(S.preserves (time n)).quasiMeasurePreserving.ae h] with x hx hy
      rw [Nat.cast_succ,add_comm (n:ℤ),Tower.act_add,hy,hx,neg_add,Tower.act_add]
  change ∀ᵐ x ∂S.measure, J (S.act (time g.toAdd) x) = S.act (time (-g.toAdd)) (J x)
  rcases Int.eq_nat_or_neg g.toAdd with ⟨n,hg|hg⟩
  · rw [hg]; exact hh n
  rw [hg,neg_neg]
  filter_upwards [(S.preserves (time (-(n:ℤ)))).quasiMeasurePreserving.ae (hh n)] with x hx
  rw [← Tower.act_add,add_neg_cancel,act_zero] at hx
  rw [hx,← Tower.act_add,add_neg_cancel,act_zero]

def reflection (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hn : normalized S (a+b+c)) (hr : reversal S 1 a b c) : Mirror S where
  J x := a+b+c-x
  mp := hn.reflect
  inv := Eventually.of_forall (fun _ ↦ sub_sub_cancel _ _)
  rev := mirror_all _ (reflected_step ha hb hc hn hr)

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeAlternative -/

/-! # Rigidity or a reversible system with stacks covering more than half -/

section

open MeasureTheory Filter Set Mixing
open scoped Topology symmDiff

namespace LightMixing.Exchange

noncomputable section

local instance : Countable Z := Multiplicative.toAdd.injective.countable

variable {S : Mixing.System Z ℝ}

def IdentityReturn (S : Mixing.System Z ℝ) :=
  ∃ p ∈ freeUltrafilters Z, ultrafilterOperator S.koopmanRep p = 1

theorem rigid_criterion (p : Ultrafilter Z) (hp : p ∈ freeUltrafilters Z)
    (h : ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
      Tendsto (fun g ↦ S.measure.real (A ∩ S.act g ⁻¹' B)) (p : Filter Z)
        (𝓝 (S.measure.real (A ∩ B)))) : IdentityReturn S := by
  have hr : FiniteRectangleLimit S p (fun _ : Unit ↦ 1) (fun _ ↦ id) := by
    intro A B hA hB
    simpa using h A B hA hB
  have hi (f) : ultrafilterOperator S.koopmanRep p f = f := by
    rw [hr.operator (fun _ ↦ MeasurePreserving.id _),Fintype.sum_unique,one_smul]
    rw [Lp.compMeasurePreserving_id]
    rfl
  exact ⟨p,hp,ContinuousLinearMap.ext hi⟩

theorem rigid_periodic (d : ℤ) (hd : d ≠ 0)
    (hf : ∀ᵐ x ∂S.measure, S.act (time d) x = x) : IdentityReturn S := by
  let p : Ultrafilter ℕ := Ultrafilter.of atTop
  have hp : (p : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  apply rigid_criterion _ (escape d hd p (fun n ↦ (n : ℤ))
    (tendsto_natCast_atTop_atTop.mono_left hp))
  intro A B _ _
  rw [Ultrafilter.coe_map,tendsto_map'_iff]
  refine (tendsto_const_nhds (x := S.measure.real (A ∩ B))).congr (fun n ↦ ?_)
  apply measureReal_congr
  filter_upwards [hf] with x hx
  exact propext (show x ∈ A ∩ B ↔ x ∈ A ∩ S.act (time (d*n)) ⁻¹' B by
    rw [mem_inter_iff,mem_inter_iff,mem_preimage,fixed_nat hx n])

variable {L u M d : ℝ}

theorem patch.rigid (h : patch S L u M d) (hn : normalized S L)
    (hl : 0 < L) (hm : 0 < M) (hd : 0 ≤ d) (hd' : d < M) :
    IdentityReturn S := by
  obtain ⟨q,hq,ht⟩ := returns (d/M)
  let p : Ultrafilter ℕ := Ultrafilter.of atTop
  have hp : (p : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hq' : Tendsto (fun n ↦ (q n : ℤ)) (p : Filter ℕ) atTop :=
    tendsto_natCast_atTop_atTop.comp (hq.mono_left hp)
  apply rigid_criterion _ (escape 1 one_ne_zero p _ hq')
  intro A B ha hb
  rw [Ultrafilter.coe_map,tendsto_map'_iff]
  simp only [one_mul,Function.comp_def]
  refine tendsto_events (fun _ ↦ ha.inter ((S.preserves _).measurable hb))
    (fun _ ↦ ha.inter hb) ?_ ((h.symmDiff hn hl hm hd hd' ht hb).mono_left hp)
    tendsto_const_nhds
  intro n x hx
  simp only [mem_symmDiff,mem_inter_iff] at hx ⊢
  tauto

def Alternative (S : Mixing.System Z ℝ) : Prop :=
  IdentityReturn S ∨
  (Nonempty (Mirror S) ∧ Nonempty (Large S) ∧ ∃ C, IsCompact C ∧ (∀ᵐ x ∂S.measure, x ∈ C))

theorem Two.alternative (R : Two S) (J : Mirror S)
    (C : Set ℝ) (hc : IsCompact C) (hs : ∀ᵐ x ∂S.measure, x ∈ C) : Alternative S := by
  by_cases ha : Irrational R.D.a
  · exact Or.inr ⟨⟨J⟩,R.large ha,C,hc,hs⟩
  have hq := Nat.pos_of_ne_zero (mt infinite_order_iff.mp ha)
  exact Or.inl (rigid_periodic _ (mul_ne_zero R.D.direction_ne
    (Int.ofNat_ne_zero.mpr (Nat.factorial_pos _).ne'))
    (R.D.period_of_rotation _ hq (addOrderOf_nsmul_eq_zero _)))

theorem Three.alternative (h : Three S) : Alternative S := by
  cases h with
  | rotation L u M d hl hm hd hd' hn hr => exact Or.inl (hr.rigid hn hl hm hd hd')
  | reversal a b c ha hb hc hn hr =>
    let J := reflection ha hb hc hn hr
    have hC : ∀ᵐ x ∂S.measure, x ∈ Icc 0 (a+b+c) :=
      hn.ae.mono (fun _ hx ↦ Ico_subset_Icc_self hx)
    rcases lt_trichotomy a c with h|h|h
    · exact (twoShort ha hb h (.inl rfl) hr hn).alternative J _ isCompact_Icc hC
    · subst c
      left
      refine rigid_periodic 2 (by decide) ?_
      filter_upwards [hn.ae] with x hx
      have hy := (Interval.reverseThree_inducing_rotation _ _ _ ha hb ha hx).1
      rw [show (2:ℤ) = 1+1 by norm_num,Tower.act_add,hr _ hx,hr _ hy]
      exact Interval.reverseThree_equal _ _ hb hx
    exact (twoShort hc hb h (.inr rfl) (reverse_inverse ha hb hc hr)
      (by rw [show c+b+a = a+b+c by ring]; exact hn)).alternative J _ isCompact_Icc hC

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeOrder -/

/-! # Concrete interval permutation and its normalized Lebesgue law -/

section

open MeasureTheory Filter Set Mixing
open LightMixing.Interval (alpha alpha_bounds)

namespace LightMixing.Exchange.Concrete

noncomputable section

def F (x : ℝ) : ℝ := if x ∈ Ico 0 2 then Interval.exchange alpha x else x

def backward (y : ℝ) : ℝ :=
  if y < alpha-1/3 then y-alpha+7/3 else if y < alpha then y-alpha+5/3 else
  if y < alpha+1/3 then y-alpha else if y < 1 then y-alpha+4/3 else y-2/3

def G (x : ℝ) : ℝ := if x ∈ Ico 0 2 then backward x else x

theorem measurable_F : Measurable F := by
  unfold F Interval.exchange
  refine Measurable.ite measurableSet_Ico ?_ measurable_id
  iterate 4
    refine Measurable.ite (measurableSet_lt measurable_id measurable_const) ?_ ?_
    · fun_prop
  fun_prop

theorem measurable_G : Measurable G := by
  unfold G backward
  refine Measurable.ite measurableSet_Ico ?_ measurable_id
  iterate 4
    refine Measurable.ite (measurableSet_lt measurable_id measurable_const) ?_ ?_
    · fun_prop
  fun_prop

/-- Each piece is a translation onto the indicated target interval. -/
def Piece (a b u v : ℝ) : Prop :=
  b-a = v-u ∧ (∀ x ∈ Ico a b, F x = u-a+x) ∧ (∀ y ∈ Ico u v, G y = a-u+y)

set_option maxHeartbeats 2000000 in
/-- In range order the pieces have the labels 5,3,1,4,2. -/
theorem order :
    Piece 0 (1/3) alpha (alpha+1/3) ∧
    Piece (1/3) (4/3) 1 2 ∧
    Piece (4/3) (5/3) (alpha-1/3) alpha ∧
    Piece (5/3) (7/3-alpha) (alpha+1/3) 1 ∧
    Piece (7/3-alpha) 2 0 (alpha-1/3) := by
  obtain ⟨ha,hb⟩ := alpha_bounds
  simp only [Piece,F,G,Interval.exchange,backward,mem_Ico]
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    refine ⟨by ring,?_,?_⟩ <;> rintro x ⟨hx,hy⟩ <;>
    rw [ite_eq_left (show 0 ≤ x ∧ x < 2 by constructor <;> linarith)] <;>
    split_ifs <;> linarith

variable {a b u v : ℝ}

theorem Piece.left (h : Piece a b u v) {x : ℝ} (hx : x ∈ Ico a b) : G (F x) = x := by
  rw [h.2.1 x hx,h.2.2 _ (show u-a+x ∈ Ico u v from
    ⟨by linarith [hx.1],by linarith [hx.2,h.1]⟩)]
  ring

theorem Piece.right (h : Piece a b u v) {x : ℝ} (hx : x ∈ Ico u v) : F (G x) = x := by
  rw [h.2.2 x hx,h.2.1 _ (show a-u+x ∈ Ico a b from
    ⟨by linarith [hx.1],by linarith [hx.2,h.1]⟩)]
  ring

def perm : ℝ ≃ᵐ ℝ where
  toFun := F
  invFun := G
  measurable_toFun := measurable_F
  measurable_invFun := measurable_G
  left_inv := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := order
    intro x
    by_cases hx : x ∈ Ico 0 2
    · rcases lt_or_ge x (1/3) with h|h
      · exact h₁.left ⟨hx.1,h⟩
      rcases lt_or_ge x (4/3) with k|k
      · exact h₂.left ⟨h,k⟩
      rcases lt_or_ge x (5/3) with l|l
      · exact h₃.left ⟨k,l⟩
      rcases lt_or_ge x (7/3-alpha) with m|m
      · exact h₄.left ⟨l,m⟩
      exact h₅.left ⟨m,hx.2⟩
    rw [F,ite_eq_right hx,G,ite_eq_right hx]
  right_inv := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := order
    intro x
    by_cases hx : x ∈ Ico 0 2
    · rcases lt_or_ge x (alpha-1/3) with h|h
      · exact h₅.right ⟨hx.1,h⟩
      rcases lt_or_ge x alpha with k|k
      · exact h₃.right ⟨h,k⟩
      rcases lt_or_ge x (alpha+1/3) with l|l
      · exact h₁.right ⟨k,l⟩
      rcases lt_or_ge x 1 with m|m
      · exact h₄.right ⟨l,m⟩
      exact h₂.right ⟨m,hx.2⟩
    rw [G,ite_eq_right hx,F,ite_eq_right hx]

theorem Piece.measure (h : Piece a b u v) {A : Set ℝ} (ha : MeasurableSet A) :
    volume.real (Ico a b ∩ (F ⁻¹' A)) = volume.real (Ico u v ∩ A) := by
  rw [← translate_volume (u-a) _ (measurableSet_Ico.inter ha)]
  congr 1
  ext x
  rw [mem_inter_iff,mem_preimage,mem_preimage,mem_inter_iff]
  have he : u-a+x ∈ Ico u v ↔ x ∈ Ico a b := by
    rw [mem_Ico,mem_Ico]
    constructor <;> rintro ⟨hx,hy⟩ <;> constructor <;> linarith [h.1]
  rw [he]
  exact and_congr_right (fun hx ↦ by rw [h.2.1 x hx])

theorem preserve {A : Set ℝ} (ha : MeasurableSet A) :
    volume.real (Ico 0 2 ∩ (F ⁻¹' A)) = volume.real (Ico 0 2 ∩ A) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := order
  obtain ⟨ha₁,ha₂⟩ := alpha_bounds
  have hm := measurable_F ha
  rw [inter_split (c := 2) (b := 1/3) (by norm_num) (by norm_num) hm,
    inter_split (c := 2) (b := 4/3) (by norm_num) (by norm_num) hm,
    inter_split (c := 2) (b := 5/3) (by norm_num) (by norm_num) hm,
    inter_split (c := 2) (b := 7/3-alpha) (by linarith) (by linarith) hm,
    h₁.measure ha,h₂.measure ha,h₃.measure ha,h₄.measure ha,h₅.measure ha,
    inter_split (a := 0) (c := 2) (b := alpha-1/3) (by linarith) (by linarith) ha,
    inter_split (a := alpha-1/3) (b := alpha) (c := 2) (by linarith) (by linarith) ha,
    inter_split (a := alpha) (b := alpha+1/3) (c := 2) (by linarith) (by linarith) ha,
    inter_split (a := alpha+1/3) (b := 1) (c := 2) (by linarith) (by linarith) ha]
  ring

end
end LightMixing.Exchange.Concrete
end

/-! ## LightMixing.ExchangeConcrete -/

/-! # The concrete normalized five-interval example -/

section

open MeasureTheory Set Mixing

namespace LightMixing.Exchange

noncomputable section

def iterateSystem {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (e : X ≃ᵐ X) (h : MeasurePreserving e μ μ) : Mixing.System Z X where
  measure := μ
  probability := inferInstance
  act := fun g ↦ ⇑((e.toEquiv : Equiv.Perm X) ^ g.toAdd)
  act_one := by rw [show (1:Z).toAdd = 0 from rfl,zpow_zero]; rfl
  act_mul := fun g f ↦ by
    rw [show (g*f).toAdd = g.toAdd+f.toAdd from rfl,zpow_add,Equiv.Perm.coe_mul]
  preserves := by
    intro g
    rcases Int.eq_nat_or_neg g.toAdd with ⟨n,hg|hg⟩
    · rw [hg,zpow_natCast,Equiv.Perm.coe_pow]
      exact h.iterate _
    rw [hg,zpow_neg,zpow_natCast,← inv_pow,Equiv.Perm.coe_pow]
    exact (h.symm e).iterate _

namespace Concrete

def μ : Measure ℝ := ENNReal.ofReal (1/2) • volume.restrict (Ico 0 2)

instance probability : IsProbabilityMeasure μ := by
  constructor
  rw [μ,Measure.smul_apply,Measure.restrict_apply_univ,Real.volume_Ico,smul_eq_mul,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem perm_preserves : MeasurePreserving perm μ μ := by
  apply MeasurePreserving.smul_measure
  refine ⟨measurable_F,?_⟩
  apply Measure.ext
  intro A ha
  rw [Measure.map_apply perm.measurable ha,Measure.restrict_apply (perm.measurable ha),
    Measure.restrict_apply ha,inter_comm,inter_comm A]
  exact (ENNReal.toReal_eq_toReal_iff'
    ((measure_mono inter_subset_left).trans_lt measure_Ico_lt_top).ne
    ((measure_mono inter_subset_left).trans_lt measure_Ico_lt_top).ne).mp (preserve ha)

def system : Mixing.System Z ℝ := iterateSystem μ perm perm_preserves

theorem five : Five system := by
  constructor
  · intro A ha
    change μ.real A = _
    rw [μ,Measure.real,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num),Measure.restrict_apply ha,inter_comm]
    rfl
  intro x hx
  change ((perm.toEquiv : Equiv.Perm ℝ) ^ (1:ℤ)) x = _
  rw [zpow_one]
  exact ite_eq_left hx

theorem example_properties :
    IsMildlyMixing system.koopmanZeroRep ∧ Conclusions system ∧
      Mixing.Disjoint system (inverse system) := five.properties

end Concrete
end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeCyclic -/

/-! # An elementary multiplicity bound for two orthogonal cyclic copies

For a unitary action with a reversing involution, two vectors interchanged by
reversal and with mutually orthogonal orbits cannot both be approximated
better than half of their squared norms from a single cyclic subspace.
The proof uses a projection and a two-by-two sum-of-squares identity. -/

section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace LightMixing.Exchange

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

structure Reversible (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  U : ℤ → H →L[ℝ] H
  J : H →L[ℝ] H
  zero : ∀ x, U 0 x = x
  add : ∀ i j x, U i (U j x) = U (i+j) x
  adj : ∀ i x y, ⟪U i x,y⟫_ℝ = ⟪x,U (-i) y⟫_ℝ
  rev : ∀ i x, J (U i x) = U (-i) (J x)
  inv : ∀ x, J (J x) = x
  symm : ∀ x y, ⟪J x,y⟫_ℝ = ⟪x,J y⟫_ℝ

namespace Reversible

variable (R : Reversible H) (f : H)

def perp : Submodule ℝ H where
  carrier := {v | ∀ i, ⟪R.U i f,v⟫_ℝ = 0}
  zero_mem' := by intro i; rw [inner_zero_right]
  add_mem' := by intro x y hx hy i; rw [inner_add_right,hx i,hy i,add_zero]
  smul_mem' := by intro c x hx i; rw [real_inner_smul_right,hx i,mul_zero]

def cyc := (R.perp f)ᗮ

instance projectable : (R.cyc f).HasOrthogonalProjection := by
  unfold cyc
  infer_instance

omit [CompleteSpace H] in
theorem mem : f ∈ R.cyc f := by
  apply ((R.perp f).mem_orthogonal' _).mpr
  intro v hv
  simpa only [R.zero] using (show ⟪R.U 0 f,v⟫_ℝ = 0 from hv 0)

omit [CompleteSpace H] in
theorem shift_perp (i : ℤ) {v : H} (hv : v ∈ R.perp f) : R.U i v ∈ R.perp f := by
  intro j
  rw [real_inner_comm,R.adj,real_inner_comm,R.add]
  exact hv _

omit [CompleteSpace H] in
theorem shift (i : ℤ) {v : H} (hv : v ∈ R.cyc f) : R.U i v ∈ R.cyc f := by
  apply ((R.perp f).mem_orthogonal' _).mpr
  intro y hy
  rw [R.adj]
  exact ((R.perp f).mem_orthogonal' _).mp hv _ (R.shift_perp f _ hy)

abbrev P := (R.cyc f).starProjection

theorem comm (i : ℤ) (v : H) : R.P f (R.U i v) = R.U i (R.P f v) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact R.shift f i ((R.cyc f).starProjection_apply_mem v)
  rw [← map_sub]
  apply ((R.cyc f).mem_orthogonal' _).mpr
  intro y hy
  rw [R.adj]
  exact ((R.cyc f).mem_orthogonal' _).mp
    (Submodule.sub_starProjection_mem_orthogonal v) _ (R.shift f _ hy)

variable (ho : ∀ n, ⟪f,R.U n (R.J f)⟫_ℝ = 0)

include ho in
omit [CompleteSpace H] in
theorem opposite {x y : H} (hx : x ∈ R.cyc f) (hy : y ∈ R.cyc f) :
    ⟪x,R.J y⟫_ℝ = 0 := by
  rw [← R.symm]
  apply ((R.perp f).mem_orthogonal _).mp hy
  intro i
  rw [← R.symm]
  apply ((R.perp f).mem_orthogonal _).mp hx
  intro j
  rw [R.rev,R.adj,R.add]
  exact ho _

theorem eval (v : H) : ⟪f,R.P f v⟫_ℝ = ⟪f,v⟫_ℝ := by
  rw [P,← Submodule.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr
    (R.mem f)]

omit [CompleteSpace H] in
theorem normJ (v : H) : ‖R.J v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,R.symm,R.inv,real_inner_self_eq_norm_sq]

theorem sq (v : H) : ⟪v,R.P f v⟫_ℝ = ‖R.P f v‖ ^ 2 := by
  rw [P,← Submodule.inner_starProjection_left_eq_right,← real_inner_self_eq_norm_sq,
    Submodule.inner_starProjection_left_eq_right _ v ((R.cyc f).starProjection v),
    Submodule.starProjection_eq_self_iff.mpr ((R.cyc f).starProjection_apply_mem v),
    real_inner_comm]

include ho in
theorem bound (v : H) : ‖R.P f v‖ ^ 2 + ‖R.P f (R.J v)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have h := sq_nonneg ‖v - (R.P f v + R.J (R.P f (R.J v)))‖
  have he := R.opposite f ho ((R.cyc f).starProjection_apply_mem v)
    ((R.cyc f).starProjection_apply_mem (R.J v))
  rw [norm_sub_sq_real,norm_add_sq_real,inner_add_right,← R.symm v,R.normJ,
    R.sq f v,R.sq f (R.J v)] at h
  change ⟪R.P f v,R.J (R.P f (R.J v))⟫_ℝ = 0 at he
  linarith

theorem swap (z : H) (i j : ℤ) :
    ⟪R.P f (R.U i z),R.P f (R.J (R.U j z))⟫_ℝ =
    ⟪R.P f (R.U j z),R.P f (R.J (R.U i z))⟫_ℝ := by
  simp only [R.rev,R.comm,R.adj,R.add,add_comm (-i) (-j)]

theorem swap_sum {I : Type*} (s : Finset I) (w : I → ℤ) (z : H) (a b : I → ℝ) :
    let x := ∑ i ∈ s, a i • R.U (w i) z
    let y := ∑ i ∈ s, b i • R.U (w i) z
    ⟪R.P f x,R.P f (R.J y)⟫_ℝ = ⟪R.P f y,R.P f (R.J x)⟫_ℝ := by
  simp only [map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [R.swap]
  ring

include ho in
theorem cost {I : Type*} (s : Finset I) (w : I → ℤ) (z : H) (a b : I → ℝ) :
    let x := ∑ i ∈ s, a i • R.U (w i) z
    let y := ∑ i ∈ s, b i • R.U (w i) z
    ‖f‖ ^ 2 ≤ ‖f-x‖ ^ 2 + ‖R.J f-y‖ ^ 2 := by
  intro x y
  have h₁ := sq_nonneg ‖f - (R.P f x + R.P f (R.J y))‖
  have h₂ := sq_nonneg ‖R.P f y - R.P f (R.J x)‖
  rw [norm_sub_sq_real,norm_add_sq_real,inner_add_right,R.eval,R.eval,← R.symm f] at h₁
  rw [norm_sub_sq_real] at h₂
  have he : ⟪R.P f x,R.P f (R.J y)⟫_ℝ = ⟪R.P f y,R.P f (R.J x)⟫_ℝ :=
    R.swap_sum f s w z a b
  rw [norm_sub_sq_real,norm_sub_sq_real,R.normJ]
  linarith [R.bound f ho x,R.bound f ho y]

end Reversible
end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeSample -/

/-! # Approximation by test functions constant on the levels of a stack -/

section

open MeasureTheory Filter Set Mixing
open scoped Topology InnerProductSpace BoundedContinuousFunction

namespace LightMixing.Exchange

noncomputable section

variable {S : Mixing.System Z ℝ}

abbrev Space (S : Mixing.System Z ℝ) := Lp ℝ 2 S.measure

def sample (S : Mixing.System Z ℝ) (g : ℝ →ᵇ ℝ) : Space S :=
  BoundedContinuousFunction.toLp 2 S.measure ℝ g

theorem sample_ae (S : Mixing.System Z ℝ) (g : ℝ →ᵇ ℝ) : (sample S g : ℝ → ℝ) =ᵐ[S.measure] g :=
  BoundedContinuousFunction.coeFn_toLp _ _ _ _

theorem sq_integrable (f : Space S) : Integrable (fun x ↦ f x ^ 2) S.measure := by
  have h : MemLp (f : ℝ → ℝ) ((2:ℕ):ENNReal) S.measure := by
    simpa using (Lp.memLp f)
  simpa only [Real.norm_eq_abs,sq_abs] using h.integrable_norm_pow (by decide)

theorem norm_sq (f : Space S) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂S.measure := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

namespace Stack

variable (P : Stack S)

def poly (a : ℕ × ℕ → ℝ) : Space S := ∑ i ∈ P.index, a i • ev S.measure (P.block_meas i)

theorem poly_ae (a : ℕ × ℕ → ℝ) :
    ∀ᵐ x ∂S.measure, P.poly a x =
      ∑ i ∈ P.index, (P.block i).indicator (fun _ ↦ a i) x := by
  have he (i : ℕ × ℕ) :
      ∀ᵐ x ∂S.measure, (a i • ev S.measure (P.block_meas i) : Space S) x =
        (P.block i).indicator (fun _ ↦ a i) x := by
    filter_upwards [Lp.coeFn_smul (a i) (ev S.measure (P.block_meas i)),
      (show (ev S.measure (P.block_meas i) : ℝ → ℝ) =ᵐ[S.measure]
        (P.block i).indicator (fun _ ↦ (1:ℝ)) from indicatorConstLp_coeFn)] with x hx hx'
    rw [hx,Pi.smul_apply,hx']
    by_cases h : x ∈ P.block i <;> simp [h]
  filter_upwards [ae_all_iff.mpr he,Lp.coeFn_finsetSum P.index
    (fun i ↦ a i • ev S.measure (P.block_meas i))] with x hx hx'
  rw [poly,hx',Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ ↦ hx i)

theorem outside (a : ℕ × ℕ → ℝ) :
    ∀ᵐ x ∂S.measure, x ∉ P.cover → P.poly a x = 0 := by
  filter_upwards [P.poly_ae a] with x hx h
  rw [hx]
  exact Finset.sum_eq_zero (fun i hi ↦ Set.indicator_of_notMem
    (fun hh ↦ h (mem_iUnion₂.mpr ⟨i,hi,hh⟩)) _)

theorem inside (a : ℕ × ℕ → ℝ) :
    ∀ᵐ x ∂S.measure, ∀ i ∈ P.index, x ∈ P.block i → P.poly a x = a i := by
  filter_upwards [P.poly_ae a] with x hx i hi hi'
  rw [hx,Finset.sum_eq_single_of_mem i hi,Set.indicator_of_mem hi']
  intro j hj he
  exact Set.indicator_of_notMem (fun h ↦ Set.disjoint_left.mp (P.sep hj hi he) h hi') _

theorem approximate {C : Set ℝ} (hC : ∀ᵐ x ∂S.measure, x ∈ C) (g : ℝ →ᵇ ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (hu : ∀ x ∈ C, ∀ y ∈ C, dist x y < P.small → dist (g x) (g y) < ε) :
    ∃ a : ℕ × ℕ → ℝ, ‖sample S g - P.poly a‖ ^ 2 ≤
      ε^2 + ∫ x in P.coverᶜ, (sample S g x)^2 ∂S.measure := by
  have hw (i : ℕ × ℕ) : ∃ v : ℝ, i ∈ P.index → ∀ x ∈ P.block i ∩ C, dist (g x) v < ε := by
    by_cases h : (P.block i ∩ C).Nonempty
    · obtain ⟨y,hy,hc⟩ := h
      exact ⟨g y,fun hi x hx ↦ hu x hx.2 y hc (P.near i hi x hx.1 y hy)⟩
    exact ⟨0,fun _ x hx ↦ False.elim (h ⟨x,hx⟩)⟩
  choose a ha using hw
  let f := sample S g
  have hm := (sq_integrable f).indicator P.cover_meas.compl
  have hv := integral_add (integrable_const (μ := S.measure) (ε^2)) hm
  rw [integral_const,probReal_univ,one_smul,integral_indicator P.cover_meas.compl] at hv
  refine ⟨a,?_⟩
  rw [norm_sq,← hv]
  apply integral_mono_ae (sq_integrable _) ((integrable_const _).add hm)
  filter_upwards [hC,P.outside a,P.inside a,Lp.coeFn_sub f (P.poly a),sample_ae S g]
    with x hx ho hi hs hg
  change (f - P.poly a : Space S) x ^ 2 ≤ ε^2 + P.coverᶜ.indicator (fun y ↦ f y ^ 2) x
  rw [hs,Pi.sub_apply]
  by_cases h : x ∈ P.cover
  · rw [Set.indicator_of_notMem (show x ∉ P.coverᶜ from not_not.mpr h),add_zero]
    obtain ⟨i,hi₁,hi₂⟩ := mem_iUnion₂.mp h
    rw [hi i hi₁ hi₂,show f x = g x from hg]
    have hh := ha i hi₁ x ⟨hi₂,hx⟩
    rw [Real.dist_eq] at hh
    nlinarith [sq_abs (g x - a i),abs_nonneg (g x - a i)]
  rw [Set.indicator_of_mem (show x ∈ P.coverᶜ from h),ho h,sub_zero]
  exact le_add_of_nonneg_left (sq_nonneg _)

end Stack
end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeEnergy -/

/-! # A stack covering most of the interval detects more than half the energy -/

section

open MeasureTheory Filter Set Mixing
open scoped Topology InnerProductSpace BoundedContinuousFunction

namespace LightMixing.Exchange.Large

noncomputable section

variable {S : Mixing.System Z ℝ} (D : Large S)

theorem weighted (f : Space S) :
    Tendsto (fun n ↦ ∫ x in (D.P n).cover, f x ∂S.measure) (D.p : Filter ℕ)
      (𝓝 (D.c * ∫ x, f x ∂S.measure)) := by
  let v (n : ℕ) := ev S.measure (D.P n).cover_meas
  have hv (n : ℕ) : ‖v n‖ ≤ 1 := by
    have h := ev_sq (μ := S.measure) (D.P n).cover_meas
    unfold v
    nlinarith [measureReal_le_one (μ := S.measure) (s := (D.P n).cover)]
  obtain ⟨z,hz⟩ := Gaussian.exists_weak_limit D.p v 1 hv
  have he : (z : ℝ → ℝ) =ᵐ[S.measure] (fun _ ↦ D.c) := by
    apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    · exact fun _ _ _ ↦ ((Lp.memLp z).integrable (by norm_num)).integrableOn
    · exact fun _ _ _ ↦ (integrable_const _).integrableOn
    intro A ha _
    have h := hz (ev S.measure ha)
    simp only [v,ev,L2.real_inner_indicatorConstLp_one_indicatorConstLp_one] at h
    rw [real_inner_comm,L2.inner_indicatorConstLp_one] at h
    rw [setIntegral_const,smul_eq_mul,mul_comm]
    exact tendsto_nhds_unique h (D.weak A ha)
  have hh : ⟪z,f⟫_ℝ = D.c * ∫ x, f x ∂S.measure := by
    rw [L2.inner_def,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
    simp [RCLike.inner_apply,mul_comm]
  have h := hz f
  simp only [v,ev,L2.inner_indicatorConstLp_one,hh] at h
  exact h

theorem energy (g : ℝ →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ x in (D.P n).coverᶜ, (sample S g x)^2 ∂S.measure) (D.p : Filter ℕ)
      (𝓝 ((1-D.c)*‖sample S g‖^2)) := by
  let f := sample S g
  have h : (sample S (g*g) : ℝ → ℝ) =ᵐ[S.measure] fun x ↦ f x ^ 2 := by
    filter_upwards [sample_ae S (g*g),sample_ae S g] with x hx hx'
    rw [hx,show f x = g x from hx',pow_two]
    rfl
  have ht := D.weighted (sample S (g*g))
  rw [integral_congr_ae h,← norm_sq] at ht
  have hr := (tendsto_const_nhds (x := ‖f‖^2)).sub ht
  rw [← one_sub_mul] at hr
  apply hr.congr
  intro n
  rw [integral_congr_ae (ae_restrict_of_ae h),norm_sq,sub_eq_iff_eq_add',
    integral_add_compl (D.P n).cover_meas (sq_integrable f)]

theorem approximate {C : Set ℝ} (hc : IsCompact C) (ha : ∀ᵐ x ∂S.measure, x ∈ C)
    (g : ℝ →ᵇ ℝ) {t : ℝ} (ht : (1-D.c)*‖sample S g‖^2 < t) :
    ∀ᶠ n in (D.p : Filter ℕ), ∃ a : ℕ × ℕ → ℝ, ‖sample S g - (D.P n).poly a‖ ^ 2 < t := by
  obtain ⟨ε,hε,hε'⟩ : ∃ ε : ℝ, 0 < ε ∧ ε^2 + (1-D.c)*‖sample S g‖^2 < t := by
    let r := t - (1-D.c)*‖sample S g‖^2
    have hr : 0 < r := sub_pos.mpr ht
    refine ⟨Real.sqrt (r/2),Real.sqrt_pos.mpr (by positivity),?_⟩
    rw [Real.sq_sqrt (by positivity)]
    unfold r
    linarith
  obtain ⟨δ,hδ,hδ'⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous g.continuous.continuousOn) ε hε
  have hl := ((D.energy g).const_add (ε^2)).eventually (gt_mem_nhds hε')
  filter_upwards [hl,D.fine.eventually (gt_mem_nhds hδ)] with n hn hn'
  obtain ⟨a,hh⟩ := (D.P n).approximate ha g hε
    (fun x hx y hy h ↦ hδ' x hx y hy (h.trans hn'))
  exact ⟨a,hh.trans_lt hn⟩

end
end LightMixing.Exchange.Large
end

/-! ## LightMixing.ExchangeCollapse -/

/-! # Two orthogonal reversed orbits vanish in a large-stack system -/

section

open MeasureTheory Filter Set Mixing
open scoped Topology InnerProductSpace BoundedContinuousFunction

namespace LightMixing.Exchange

noncomputable section

variable {S : Mixing.System Z ℝ} (D : Large S)

theorem Large.approx_half {C : Set ℝ} (hc : IsCompact C) (ha : ∀ᵐ x ∂S.measure, x ∈ C)
    {f : Space S} (hf : f ≠ 0) :
    ∀ᶠ n in (D.p : Filter ℕ), ∃ a : ℕ × ℕ → ℝ, ‖f - (D.P n).poly a‖ ^ 2 < ‖f‖^2/2 := by
  have hpos : 0 < ‖f‖^2 := pow_pos (norm_pos_iff.mpr hf) _
  have h : max 0 ((1-D.c)*‖f‖^2) < ‖f‖^2/2 := by
    rw [max_lt_iff]
    constructor
    · linarith
    nlinarith [D.pos]
  obtain ⟨t,ht₀,ht₁⟩ := exists_between h
  obtain ⟨ht,h₁⟩ := max_lt_iff.mp ht₀
  let O := {v : Space S | (1-D.c)*‖v‖^2 < t ∧ (‖f-v‖ + Real.sqrt t)^2 < ‖f‖^2/2}
  have hO : IsOpen O :=
    (isOpen_lt (by fun_prop : Continuous fun v : Space S ↦ (1-D.c)*‖v‖^2) continuous_const).inter
      (isOpen_lt (by fun_prop : Continuous fun v : Space S ↦ (‖f-v‖ + Real.sqrt t)^2)
        continuous_const)
  have hne : f ∈ O := ⟨h₁,by rw [sub_self,norm_zero,zero_add,Real.sq_sqrt ht.le]; exact ht₁⟩
  obtain ⟨g,hg⟩ := (BoundedContinuousFunction.toLp_denseRange ℝ S.measure ℝ
    (p := 2) (by norm_num)).exists_mem_open hO ⟨f,hne⟩
  have hg₁ : (1-D.c)*‖sample S g‖^2 < t := hg.1
  have hg₂ : (‖f-sample S g‖ + Real.sqrt t)^2 < ‖f‖^2/2 := hg.2
  filter_upwards [D.approximate hc ha g hg₁] with n hn
  obtain ⟨a,ha'⟩ := hn
  have hs : ‖sample S g - (D.P n).poly a‖ ≤ Real.sqrt t := by
    nlinarith [Real.sq_sqrt ht.le,Real.sqrt_nonneg t]
  have he := (norm_sub_le_norm_sub_add_norm_sub f (sample S g) ((D.P n).poly a)).trans
    (add_le_add_right hs _)
  exact ⟨a,(pow_le_pow_left₀ (norm_nonneg _) he 2).trans_lt hg₂⟩

include D in
theorem Large.collapse {C : Set ℝ} (hc : IsCompact C) (ha : ∀ᵐ x ∂S.measure, x ∈ C)
    (R : Reversible (Space S))
    (hu : ∀ n v, R.U n v = Lp.compMeasurePreserving _ (S.preserves (time n)) v)
    (f : Space S) (ho : ∀ n, ⟪f,R.U n (R.J f)⟫_ℝ = 0) : f = 0 := by
  by_contra h
  have hh : R.J f ≠ 0 := by
    intro he
    have he' := R.inv f
    rw [he,map_zero] at he'
    exact h he'.symm
  obtain ⟨n,⟨a,ha'⟩,b,hb'⟩ := ((D.approx_half hc ha h).and (D.approx_half hc ha hh)).exists
  let P := D.P n
  have hp (v : ℕ × ℕ → ℝ) : (∑ i ∈ P.index, v i • R.U (P.w i) (ev S.measure P.meas)) =
      (D.P n).poly v := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hu,ev_comp]
    rfl
  have he := R.cost f ho P.index P.w (ev S.measure P.meas) a b
  dsimp only at he
  rw [hp a,hp b] at he
  rw [R.normJ] at hb'
  linarith

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeRepresentation -/

/-! # The real Koopman action and its reversing involution -/

section

open MeasureTheory Filter Set Mixing
open scoped Topology InnerProductSpace

namespace LightMixing.Exchange

noncomputable section

variable {S : Mixing.System Z ℝ}

def pull {F : ℝ → ℝ} (h : MeasurePreserving F S.measure S.measure) :
    Space S →L[ℝ] Space S :=
  (Lp.compMeasurePreservingₗᵢ ℝ F h).toContinuousLinearMap

theorem pull_eval {F : ℝ → ℝ} (h : MeasurePreserving F S.measure S.measure) (f : Space S) :
    (pull h f : ℝ → ℝ) =ᵐ[S.measure] f ∘ F :=
  Lp.coeFn_compMeasurePreserving f h

theorem pull_comp {F G : ℝ → ℝ} (h : MeasurePreserving F S.measure S.measure)
    (k : MeasurePreserving G S.measure S.measure) (v : Space S) :
    pull h (pull k v) = pull (k.comp h) v :=
  (Lp.compMeasurePreserving_comp_apply v k h).symm

theorem pull_eq {F G : ℝ → ℝ} {h : MeasurePreserving F S.measure S.measure}
    {k : MeasurePreserving G S.measure S.measure} (he : F =ᵐ[S.measure] G) (v : Space S) :
    pull h v = pull k v := by
  apply Lp.ext
  exact (pull_eval h v).trans ((he.fun_comp v).trans (pull_eval k v).symm)

theorem pull_id {F : ℝ → ℝ} {h : MeasurePreserving F S.measure S.measure}
    (he : F =ᵐ[S.measure] id) (v : Space S) : pull h v = v :=
  (pull_eq (k := MeasurePreserving.id S.measure) he v).trans (Lp.compMeasurePreserving_id_apply v)

theorem pull_inner {F G : ℝ → ℝ} (h : MeasurePreserving F S.measure S.measure)
    (k : MeasurePreserving G S.measure S.measure) (he : G ∘ F =ᵐ[S.measure] id)
    (f g : Space S) : ⟪pull h f,g⟫_ℝ = ⟪f,pull k g⟫_ℝ := by
  have hi : ⟪pull h f,pull h (pull k g)⟫_ℝ = ⟪f,pull k g⟫_ℝ :=
    (Lp.compMeasurePreservingₗᵢ ℝ F h : Space S →ₗᵢ[ℝ] Space S).inner_map_map f (pull k g)
  rw [pull_comp,pull_id he] at hi
  exact hi

namespace Mirror

variable (R : Mirror S)

def representation : Reversible (Space S) where
  U n := pull (S.preserves (time n))
  J := pull R.mp
  zero v := pull_id (EventuallyEq.of_eq S.act_one) v
  add i j v := by
    rw [pull_comp]
    apply pull_eq
    exact Eventually.of_forall (fun x ↦ (act_comm j i x).trans (Tower.act_add i j x).symm)
  adj i f g := pull_inner _ _ (Eventually.of_forall (fun x ↦ by
    rw [Function.comp_apply,← Tower.act_add,neg_add_cancel,act_zero,id_eq])) _ _
  rev i v := by
    rw [pull_comp,pull_comp]
    apply pull_eq
    filter_upwards [R.rev (time (-i))] with x hx
    change R.J (S.act (time (-i)) x) = S.act (time (- -i)) (R.J x) at hx
    rw [neg_neg] at hx
    exact hx.symm
  inv f := by rw [pull_comp]; exact pull_id R.inv _
  symm f g := pull_inner R.mp R.mp R.inv f g

theorem inner (f : Space S) (n : ℤ) :
    ⟪f,R.representation.U n (R.representation.J f)⟫_ℝ =
      ∫ x, f x * f ((R.shift n).J x) ∂S.measure := by
  change ⟪f,pull (S.preserves (time n)) (pull R.mp f)⟫_ℝ = _
  rw [pull_comp,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [pull_eval (R.mp.comp (S.preserves (time n))) f] with x hx
  rw [hx]
  simp [RCLike.inner_apply,shift,mul_comm]

end Mirror
end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeJoin -/

/-! # Inverse-disjoint systems are disjoint from reversible large-stack systems -/

section

open MeasureTheory Filter Set Mixing ProbabilityTheory
open scoped Topology InnerProductSpace ProbabilityTheory

namespace LightMixing.Exchange

noncomputable section

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {S : Mixing.System Z ℝ} {V : Mixing.System Z X} {μ : Measure (ℝ × X)}
    (h : IsJoining S V μ) (R : Mirror S)

def statistic (A : Set X) (x : ℝ) := (h.conditionalSecond x).real A

theorem statistic_meas {A : Set X} (ha : MeasurableSet A) : Measurable (statistic h A) :=
  (h.conditionalSecond.measurable_coe ha).ennreal_toReal

theorem statistic_mem {A : Set X} (ha : MeasurableSet A) :
    MemLp (statistic h A) 2 S.measure := by
  refine MemLp.of_bound (statistic_meas h ha).aestronglyMeasurable 1 (Eventually.of_forall ?_)
  intro x
  rw [Real.norm_eq_abs,statistic,abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

theorem statistic_mean {A : Set X} (ha : MeasurableSet A) :
    (∫ x, statistic h A x ∂S.measure) = V.measure.real A := by
  rw [Measure.real,← h.conditionalSecond_barycenter,
    Measure.bind_apply ha h.conditionalSecond.aemeasurable]
  exact integral_toReal (h.conditionalSecond.measurable_coe ha).aemeasurable
    (Eventually.of_forall fun _ ↦ measure_lt_top _ _)

include R in
theorem centered (hd : Mixing.Disjoint V (inverse V)) {A : Set X} (ha : MeasurableSet A) :
    (∫ x, (statistic h A x - V.measure.real A) *
      (statistic h A (R.J x) - V.measure.real A) ∂S.measure) = 0 := by
  let f := statistic h A
  let c := V.measure.real A
  have hf : Measurable f := statistic_meas h ha
  have hi : Integrable f S.measure := (statistic_mem h ha).integrable (by norm_num)
  have hj : Integrable (fun x ↦ f (R.J x)) S.measure := by
    refine Integrable.of_bound (hf.comp R.mp.measurable).aestronglyMeasurable 1
      (Eventually.of_forall ?_)
    intro x
    unfold f statistic
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hi' : Integrable (fun x ↦ f x * f (R.J x)) S.measure := by
    refine hj.bdd_mul (c := 1) hf.aestronglyMeasurable (Eventually.of_forall ?_)
    intro x
    unfold f statistic
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have h₀ : (∫ x, f x ∂S.measure) = c := statistic_mean h ha
  have h₁ : (∫ x, f (R.J x) ∂S.measure) = c := by
    rw [← integral_map R.mp.aemeasurable hf.aestronglyMeasurable,R.mp.map_eq,h₀]
  have h₂ : (∫ x, f x * f (R.J x) ∂S.measure) = c^2 := mirror_mean h R hd ha
  have he (x : ℝ) : (statistic h A x - V.measure.real A) *
      (statistic h A (R.J x) - V.measure.real A) =
      f x * f (R.J x) - c * f x - c * f (R.J x) + c^2 := by
    change (f x-c)*(f (R.J x)-c) = _
    ring
  simp only [he]
  have h₃ : Integrable (fun x ↦ f x * f (R.J x) - c * f x) S.measure := hi'.sub (hi.const_mul c)
  have h₄ : Integrable (fun x ↦ f x * f (R.J x) - c * f x - c * f (R.J x)) S.measure :=
    h₃.sub (hj.const_mul c)
  rw [integral_add h₄ (integrable_const _),
    integral_sub h₃ (hj.const_mul c),
    integral_sub hi' (hi.const_mul c),integral_const_mul,integral_const_mul,
    integral_const,probReal_univ,one_smul,h₀,h₁,h₂]
  ring

include R in
theorem null_statistic (D : Large S) {C : Set ℝ} (hc : IsCompact C)
    (hu : ∀ᵐ x ∂S.measure, x ∈ C) (hd : Mixing.Disjoint V (inverse V))
    {A : Set X} (ha : MeasurableSet A) :
    statistic h A =ᵐ[S.measure] fun _ ↦ V.measure.real A := by
  let g (x : ℝ) := statistic h A x - V.measure.real A
  have hg : MemLp g 2 S.measure := (statistic_mem h ha).sub (memLp_const _)
  let f := hg.toLp g
  have hf : (f : ℝ → ℝ) =ᵐ[S.measure] g := hg.coeFn_toLp
  have hz : f = 0 := by
    apply D.collapse hc hu R.representation (fun _ _ ↦ rfl)
    intro n
    rw [R.inner,← centered h (R.shift n) hd ha]
    apply integral_congr_ae
    filter_upwards [hf,(R.shift n).mp.quasiMeasurePreserving.ae hf] with x hx hx'
    rw [hx,hx']
  have hzero : g =ᵐ[S.measure] 0 := hf.symm.trans (by rw [hz]; exact Lp.coeFn_zero _ _ _)
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.mp hx

include R in
theorem disjoint_large (D : Large S) {C : Set ℝ} (hc : IsCompact C)
    (hu : ∀ᵐ x ∂S.measure, x ∈ C) (hd : Mixing.Disjoint V (inverse V)) :
    Mixing.Disjoint S V := by
  intro ν j
  have := j.probability
  apply Measure.ext_prod
  intro B A hb ha
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← j.compProd_conditionalSecond,Measure.compProd_apply_prod hb ha,Measure.prod_prod,
    ENNReal.toReal_mul,← integral_toReal (j.conditionalSecond.measurable_coe ha).aemeasurable
      (Eventually.of_forall fun _ ↦ measure_lt_top _ _)]
  change (∫ x in B, statistic j A x ∂S.measure) = _
  rw [integral_congr_ae (ae_restrict_of_ae (null_statistic j R D hc hu hd ha)),
    setIntegral_const,smul_eq_mul]
  rfl

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeMain -/

/-! # Theorem 5.5, including disjointness from all three-interval exchanges -/

section

open MeasureTheory Filter Set Mixing

namespace LightMixing.Exchange

noncomputable section

local instance : Countable Z := Multiplicative.toAdd.injective.countable

variable {X : Type} [MeasurableSpace X] {V : Mixing.System Z X} {S : Mixing.System Z ℝ}

theorem IdentityReturn.disjoint (h : IdentityReturn S) (hm : IsMildlyMixing V.koopmanZeroRep) :
    Mixing.Disjoint V S := by
  obtain ⟨p,hp,hi⟩ := h
  have hsub : Intertwines S.koopmanZeroRep S.koopmanRep (meanZero S.measure).subtypeL :=
    fun _ _ ↦ rfl
  have he (v) : ultrafilterOperator S.koopmanZeroRep p v = v := by
    apply Subtype.ext
    exact (hsub.ultrafilter p v).trans (by rw [hi]; rfl)
  intro μ j
  apply j.eq_prod_of_crossOperator_zero
  apply ContinuousLinearMap.ext
  intro v
  change j.crossOperator v = 0
  by_contra hn
  have h' := lemma3_2 V hm p hp _ hn
  rw [← j.crossOperator_intertwines.ultrafilter,he] at h'
  exact lt_irrefl _ h'

/-- The three-interval conclusion uses a direct multiplicity estimate.
The two orthogonal orbits supplied by a nonproduct joining cannot both
fit into a sequence of interval stacks of limiting mass above one half. -/
theorem disjoint_three [StandardBorelSpace X]
    (hm : IsMildlyMixing V.koopmanZeroRep) (hd : Mixing.Disjoint V (inverse V))
    (h : Three S) : Mixing.Disjoint V S := by
  have : Nonempty X := ⟨(Eventually.exists (Eventually.of_forall (f := ae V.measure)
    (fun _ ↦ True.intro))).choose⟩
  rcases h.alternative with hi|⟨⟨J⟩,⟨D⟩,C,hc,hs⟩
  · exact hi.disjoint hm
  exact (disjoint_large J D hc hs hd).symm

theorem theorem5_5 (H : Five S) :
    IsMildlyMixing S.koopmanZeroRep ∧ Conclusions S ∧
    Mixing.Disjoint S (inverse S) ∧ ∀ R, Three R → Mixing.Disjoint S R :=
  ⟨H.mild,H.classes,H.disjoint_inverse,fun _ h ↦ disjoint_three H.mild H.disjoint_inverse h⟩

theorem theorem5_5_example :
    ∃ S, Five S ∧ IsMildlyMixing S.koopmanZeroRep ∧ Conclusions S ∧
      Mixing.Disjoint S (inverse S) ∧ ∀ R, Three R → Mixing.Disjoint S R :=
  ⟨Concrete.system,Concrete.five,theorem5_5 Concrete.five⟩

end
end LightMixing.Exchange
end
