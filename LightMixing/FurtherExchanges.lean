module

public import LightMixing.FiveIntervals
public import LightMixing.ThreeIntervals

@[expose] public section

/-! ## LightMixing.ExchangeExtrasDistribution -/

/-! # Exact jump probabilities at the selected positive-drift convergents -/

section

open MeasureTheory Filter Set Mixing
open LightMixing.Interval (alpha)

namespace LightMixing.Exchange

noncomputable section

theorem jump_wrap {x : T} {h : ℝ} (hh : 0 < h) (hu : h < 1/3)
    (hx : x ∈ window 0 h) : jump x h = -1 := by
  have hw := (wrap_iff x hh hu).mp hx
  rw [jump,thirds,thirds,rep_step x hh hu,ite_eq_right hw.not_gt,Interval.roof,Interval.roof]
  split_ifs <;> first | norm_num; done | exfalso; linarith [(rep_mem x).2]

theorem jump_zero_off {x : T} {h : ℝ} (hh : 0 < h) (hu : h < 1/3)
    (h₀ : x ∉ window 0 h) (h₁ : x ∉ window 1 h) (h₂ : x ∉ window 2 h) :
    jump x h = 0 := by
  rw [wrap_iff x hh hu] at h₀
  rw [mid_iff x hh hu _ (.inl rfl)] at h₁
  rw [mid_iff x hh hu _ (.inr rfl)] at h₂
  push_cast at h₁ h₂
  rw [jump,thirds,thirds,rep_step x hh hu,ite_eq_left (lt_of_not_ge h₀),Interval.roof,Interval.roof]
  push Not at h₁ h₂
  split_ifs <;> first | norm_num; done | exfalso; grind

namespace Return

variable (r : Return)

/-- The union of the two descending families. -/
def falling := windows 0 r.q r.δ ∪ windows 2 r.q r.δ

def increments (x : T) := (r.labels x).2 - (r.labels x).1

theorem down {x : T} (hx : x ∈ r.falling) : r.increments x = -1 := by
  rw [increments,r.change]
  rcases hx with h|h
  · obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp h
    rw [r.spaced.height_jump r.drift r.small (Finset.mem_range.mp hi) le_rfl hi']
    exact jump_wrap r.drift r.small hi'
  · obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp h
    rw [r.spaced.height_jump r.drift r.small (Finset.mem_range.mp hi) le_rfl hi']
    exact jump_down r.drift r.small hi'

theorem unchanged {x : T} (hx : x ∉ windows 1 r.q r.δ) (hy : x ∉ r.falling) :
    r.increments x = 0 := by
  rw [increments,r.change,height_diff]
  refine Finset.sum_eq_zero fun i hi ↦ jump_zero_off r.drift r.small ?_ ?_ ?_
  · exact fun h ↦ hy (.inl (mem_iUnion₂.mpr ⟨i,hi,h⟩))
  · exact fun h ↦ hx (mem_iUnion₂.mpr ⟨i,hi,h⟩)
  · exact fun h ↦ hy (.inr (mem_iUnion₂.mpr ⟨i,hi,h⟩))

theorem falling_volume : volume.real r.falling = 2*r.q*r.δ := by
  have hd : _root_.Disjoint (windows 0 r.q r.δ) (windows 2 r.q r.δ) := by
    apply Set.disjoint_left.mpr
    intro x h₀ h₂
    obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp h₀
    obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp h₂
    have he := r.spaced.unique x (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hi' hj'
    subst j
    have h₁ := (wrap_iff _ r.drift r.small).mp hi'
    have h₂ := (mid_iff _ r.drift r.small _ (.inr rfl)).mp hj'
    push_cast at h₂
    linarith [h₂.1,show (r.q:ℝ)*alpha-r.p < 1/3 from r.small]
  rw [falling,measureReal_union hd (windows_meas _ _ _),
    r.spaced.windows_volume le_rfl r.drift r.small,
    r.spaced.windows_volume le_rfl r.drift r.small]
  ring

theorem distribution :
    volume.real {x | r.increments x = 2} = r.q*r.δ ∧
    volume.real {x | r.increments x = -1} = 2*r.q*r.δ ∧
    volume.real {x | r.increments x = 0} = 1-3*r.q*r.δ := by
  let U := windows 1 r.q r.δ
  have hd : _root_.Disjoint U r.falling :=
    Set.disjoint_left.mpr fun x hx hy ↦
      (by decide : (2:ℤ) ≠ -1) ((r.up x hx).symm.trans (r.down hy))
  have hu (x : T) (h : x ∈ U) : r.increments x = 2 := r.up x h
  have ha : {x | r.increments x = 2} = U := by
    ext x
    by_cases hx : x ∈ U
    · exact iff_of_true (hu x hx) hx
    refine iff_of_false ?_ hx
    by_cases hy : x ∈ r.falling
    · simp [r.down hy]
    simp [r.unchanged hx hy]
  have hb : {x | r.increments x = -1} = r.falling := by
    ext x
    by_cases hx : x ∈ r.falling
    · exact iff_of_true (r.down hx) hx
    refine iff_of_false ?_ hx
    by_cases hy : x ∈ U
    · simp [hu x hy]
    simp [r.unchanged hy hx]
  have hc : {x | r.increments x = 0} = (U ∪ r.falling)ᶜ := by
    ext x
    rw [mem_ofPred_eq,mem_compl_iff,mem_union]
    by_cases hx : x ∈ U
    · simp [hu x hx,hx]
    by_cases hy : x ∈ r.falling
    · simp [r.down hy,hy]
    simp [r.unchanged hx hy,hx,hy]
  have hm : MeasurableSet r.falling := (windows_meas _ _ _).union (windows_meas _ _ _)
  have hU : volume.real U = r.q*r.δ := r.spaced.windows_volume le_rfl r.drift r.small 1
  rw [ha,hb,hc,hU,r.falling_volume,measureReal_compl ((windows_meas _ _ _).union hm),
    measureReal_union hd hm,hU,r.falling_volume]
  simp
  ring

end Return

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeExtrasPermutations -/

/-! # An arbitrary three-interval permutation reduces to a reversal or a rotation -/

section

open MeasureTheory Filter Set Mixing

namespace LightMixing.Exchange

noncomputable section

/-- Each piece translates by its image left endpoint minus its original
left endpoint. The values of σ are the three image ranks, starting at zero. -/
def permuteThree (σ : Equiv.Perm (Fin 3)) (a b c x : ℝ) :=
  if x < a then x + ((if σ 1 < σ 0 then b else 0) + (if σ 2 < σ 0 then c else 0))
  else if x < a+b then x-a + ((if σ 0 < σ 1 then a else 0) + (if σ 2 < σ 1 then c else 0))
  else x-(a+b) + ((if σ 0 < σ 2 then a else 0) + (if σ 1 < σ 2 then b else 0))

variable {R : Mixing.System Z ℝ}

def ThreePermutation (R : Mixing.System Z ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (a b c : ℝ), 0 < a ∧ 0 < b ∧ 0 < c ∧
    normalized R (a+b+c) ∧ ∀ x ∈ Ico 0 (a+b+c), R.act (time 1) x = permuteThree σ a b c x

theorem ThreePermutation.classify (h : ThreePermutation R) : Three R := by
  obtain ⟨σ,a,b,c,ha,hb,hc,hn,hr⟩ := h
  have h₁ : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h₂ : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h₃ : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have cases :
      (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) ∨ (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) ∨
      (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2) ∨ (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨
      (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) ∨ (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0) := by omega
  rcases cases with ⟨x₀,x₁,x₂⟩|⟨x₀,x₁,x₂⟩|⟨x₀,x₁,x₂⟩|⟨x₀,x₁,x₂⟩|⟨x₀,x₁,x₂⟩|⟨x₀,x₁,x₂⟩
  refine .rotation _ 0 (a+b+c) 0 (by linarith) (by linarith) le_rfl (by linarith) hn ?_
  rotate_left
  refine .rotation _ a (b+c) c (by linarith) (by linarith) hc.le (by linarith) hn ?_
  rotate_left
  refine .rotation _ 0 (a+b) b (by linarith) (by linarith) hb.le (by linarith) hn ?_
  rotate_left
  refine .rotation _ 0 (a+b+c) c (by linarith) (by linarith) hc.le (by linarith) hn ?_
  rotate_left
  refine .rotation _ 0 (a+b+c) (b+c) (by linarith) (by linarith) (by linarith) (by linarith) hn ?_
  rotate_left
  · refine .reversal a b c ha hb hc hn ?_
    intro x hx
    rw [hr x hx]
    simp [permuteThree,x₀,x₁,x₂,Interval.reverseThree]
    split_ifs <;> linarith
  all_goals
    constructor
    · intro x hx hy
      rw [hr x hx]
      simp only [mem_Ico,not_and_or,not_le,not_lt] at hy
      rcases hx with ⟨hx,hx'⟩
      simp only [permuteThree,x₀,x₁,x₂]
      grind
    · rintro x ⟨hx,hx'⟩
      rw [hr x ⟨by linarith,by linarith⟩]
      simp [permuteThree,x₀,x₁,x₂,Interval.rotate]
      grind

theorem proposition5_4_permutation (h : ThreePermutation R) : Conclusions R :=
  proposition5_4 h.classify

theorem theorem5_5_permutation {S : Mixing.System Z ℝ} (h : Five S) (hr : ThreePermutation R) :
    Mixing.Disjoint S R := (theorem5_5 h).2.2.2 R hr.classify

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeNegative -/

/-! # Reversing the signs of the jumps for a negative rotation error

For any reduced p/q satisfying the small-error and mod-three conditions
with qα−p negative, the positive length used to count windows is p−qα.
The actual q-step displacement goes in the opposite direction. -/

section

open MeasureTheory Filter Set Mixing
open LightMixing.Interval (alpha)

namespace LightMixing.Exchange

noncomputable section

structure NegativeReturn where
  p : ℤ
  q : ℕ
  pos : 0 < q
  residue : q % 3 ≠ 0
  coprime : p.natAbs.Coprime q
  negative : (q : ℝ)*alpha - p < 0
  bound : (q:ℝ)*|(q:ℝ)*alpha - p| < 1/7

namespace NegativeReturn

variable (r : NegativeReturn)

def δ := (r.p:ℝ) - r.q*alpha

theorem drift : 0 < r.δ := by unfold δ; linarith [r.negative]

theorem abs_error : |(r.q:ℝ)*alpha - r.p| = r.δ := by
  rw [abs_of_neg r.negative,neg_sub,δ]

theorem bound' : (r.q:ℝ)*r.δ < 1/7 := by rw [← r.abs_error]; exact r.bound

theorem small : r.δ < 1/3 := by
  have h : (1:ℝ) ≤ r.q := by exact_mod_cast r.pos
  nlinarith [r.bound',r.drift]

theorem coprime_three : Nat.Coprime 3 r.q := by
  exact (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr
    (fun h ↦ r.residue (Nat.mod_eq_zero_of_dvd h))

theorem grid_gap (m b k : ℤ) (hm : m ≠ 0) (hq : m.natAbs < r.q) :
    1 ≤ |3*(m:ℝ)*r.p - b*r.q - 3*k*r.q| := by
  let d := 3*m*r.p - b*r.q - 3*k*r.q
  have hd : d ≠ 0 := by
    intro he
    have hf : (r.q : ℤ) ∣ m*(3*r.p) := by
      refine ⟨b+3*k,?_⟩
      unfold d at he
      linarith
    have hp : IsCoprime r.p (r.q:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using r.coprime)
    have hc : IsCoprime (3:ℤ) (r.q:ℤ) := by exact_mod_cast r.coprime_three.isCoprime
    have hdiv := (hc.mul_left hp).symm.dvd_of_dvd_mul_right hf
    exact hq.not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero hdiv hm)
  have hf : 1 ≤ |d| := Int.add_one_le_of_lt (abs_pos.mpr hd)
  exact_mod_cast hf

theorem spaced : Spaced r.q r.δ := by
  intro m b k hm hq
  have hv := r.grid_gap m b k hm hq
  have he : 3*(m:ℝ)*r.p - b*r.q - 3*k*r.q =
      3*r.q*(m*alpha-b/3-k) + 3*m*r.δ := by unfold δ; ring
  rw [he] at hv
  have hu := hv.trans (abs_add_le _ _)
  have hq' : 0 < (r.q:ℝ) := by exact_mod_cast r.pos
  rw [abs_mul,abs_mul _ r.δ,abs_of_pos (by positivity : (0:ℝ)<3*r.q),abs_of_pos r.drift,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)] at hu
  have hl : |(m:ℝ)| < r.q := by exact_mod_cast (show |m| < (r.q:ℤ) by rw [← Int.natCast_natAbs]; omega)
  by_contra! hf
  linarith [mul_lt_mul_of_pos_left hf hq',mul_lt_mul_of_pos_right hl r.drift,r.bound']

/-- The union of the two descending families for the positive auxiliary displacement. -/
def falling := windows 0 r.q r.δ ∪ windows 2 r.q r.δ

def increments (x : T) :=
  (height alpha thirds r.q (x + (r.δ:T)) : ℤ) - height alpha thirds r.q x

theorem up (x : T) (hx : x ∈ windows 1 r.q r.δ) : r.increments x = 2 := by
  obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp hx
  rw [increments,r.spaced.height_jump r.drift r.small (Finset.mem_range.mp hi) le_rfl h]
  exact jump_up r.drift r.small h

theorem down {x : T} (hx : x ∈ r.falling) : r.increments x = -1 := by
  rw [increments]
  rcases hx with h|h
  · obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp h
    rw [r.spaced.height_jump r.drift r.small (Finset.mem_range.mp hi) le_rfl hi']
    exact jump_wrap r.drift r.small hi'
  · obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp h
    rw [r.spaced.height_jump r.drift r.small (Finset.mem_range.mp hi) le_rfl hi']
    exact jump_down r.drift r.small hi'

theorem unchanged {x : T} (hx : x ∉ windows 1 r.q r.δ) (hy : x ∉ r.falling) :
    r.increments x = 0 := by
  rw [increments,height_diff]
  refine Finset.sum_eq_zero fun i hi ↦ jump_zero_off r.drift r.small ?_ ?_ ?_
  · exact fun h ↦ hy (.inl (mem_iUnion₂.mpr ⟨i,hi,h⟩))
  · exact fun h ↦ hx (mem_iUnion₂.mpr ⟨i,hi,h⟩)
  · exact fun h ↦ hy (.inr (mem_iUnion₂.mpr ⟨i,hi,h⟩))

theorem falling_volume : volume.real r.falling = 2*r.q*r.δ := by
  have hd : _root_.Disjoint (windows 0 r.q r.δ) (windows 2 r.q r.δ) := by
    apply Set.disjoint_left.mpr
    intro x h₀ h₂
    obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp h₀
    obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp h₂
    have he := r.spaced.unique x (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hi' hj'
    subst j
    have h₁ := (wrap_iff _ r.drift r.small).mp hi'
    have h₂ := (mid_iff _ r.drift r.small _ (.inr rfl)).mp hj'
    push_cast at h₂
    linarith [h₂.1,r.small]
  rw [falling,measureReal_union hd (windows_meas _ _ _),
    r.spaced.windows_volume le_rfl r.drift r.small,
    r.spaced.windows_volume le_rfl r.drift r.small]
  ring

theorem forward_distribution :
    volume.real {x | r.increments x = 2} = r.q*r.δ ∧
    volume.real {x | r.increments x = -1} = 2*r.q*r.δ ∧
    volume.real {x | r.increments x = 0} = 1-3*r.q*r.δ := by
  let U := windows 1 r.q r.δ
  have hd : _root_.Disjoint U r.falling :=
    Set.disjoint_left.mpr fun x hx hy ↦
      (by decide : (2:ℤ) ≠ -1) ((r.up x hx).symm.trans (r.down hy))
  have hu (x : T) (h : x ∈ U) : r.increments x = 2 := r.up x h
  have ha : {x | r.increments x = 2} = U := by
    ext x
    by_cases hx : x ∈ U
    · exact iff_of_true (hu x hx) hx
    refine iff_of_false ?_ hx
    by_cases hy : x ∈ r.falling
    · simp [r.down hy]
    simp [r.unchanged hx hy]
  have hb : {x | r.increments x = -1} = r.falling := by
    ext x
    by_cases hx : x ∈ r.falling
    · exact iff_of_true (r.down hx) hx
    refine iff_of_false ?_ hx
    by_cases hy : x ∈ U
    · simp [hu x hy]
    simp [r.unchanged hy hx]
  have hc : {x | r.increments x = 0} = (U ∪ r.falling)ᶜ := by
    ext x
    rw [mem_ofPred_eq,mem_compl_iff,mem_union]
    by_cases hx : x ∈ U
    · simp [hu x hx,hx]
    by_cases hy : x ∈ r.falling
    · simp [r.down hy,hy]
    simp [r.unchanged hx hy,hx,hy]
  have hm : MeasurableSet r.falling := (windows_meas _ _ _).union (windows_meas _ _ _)
  have hU : volume.real U = r.q*r.δ := r.spaced.windows_volume le_rfl r.drift r.small 1
  rw [ha,hb,hc,hU,r.falling_volume,measureReal_compl ((windows_meas _ _ _).union hm),
    measureReal_union hd hm,hU,r.falling_volume]
  simp
  ring


/-- The actual negative displacement, using the same pair labels as the triple law. -/
def change (x : T) :=
  let b := errorPair alpha thirds r.q (2*r.q) x
  b.2 - b.1

theorem reversed (x : T) : r.change (x + (r.δ:T)) = -r.increments x := by
  have he : visit alpha r.q (x + (r.δ:T)) = x := by
    rw [visit,δ,AddCircle.coe_sub,coe_int,← nsmul_eq_mul,AddCircle.coe_nsmul,
      zero_sub,add_assoc,neg_add_cancel,add_zero]
  simp only [change,errorPair,he,increments]
  ring

theorem reversed_law (k : ℤ) :
    volume.real {x | r.change x = k} = volume.real {x | r.increments x = -k} := by
  have hm : Measurable r.change := by
    have h : Measurable (errorPair alpha thirds r.q (2*r.q)) :=
      pair_meas thirds thirds_meas _ _
    exact h.snd.sub h.fst
  rw [← (rot_preserving (r.δ:T)).measureReal_preimage
    (measurableSet_eq_fun hm (measurable_const (a := k))).nullMeasurableSet]
  congr 1
  ext x
  simp only [mem_preimage,mem_ofPred_eq,r.reversed]
  omega

theorem distribution :
    volume.real {x | r.change x = -2} = r.q*|(r.q:ℝ)*alpha-r.p| ∧
    volume.real {x | r.change x = 1} = 2*r.q*|(r.q:ℝ)*alpha-r.p| ∧
    volume.real {x | r.change x = 0} = 1-3*r.q*|(r.q:ℝ)*alpha-r.p| := by
  rw [r.abs_error,r.reversed_law,r.reversed_law,r.reversed_law,neg_neg,neg_zero]
  exact r.forward_distribution

end NegativeReturn
end
end LightMixing.Exchange
end
