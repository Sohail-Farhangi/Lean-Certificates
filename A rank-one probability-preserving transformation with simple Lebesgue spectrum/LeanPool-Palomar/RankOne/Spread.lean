/-
Portions adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood,
revision 0364b3e06d1c3b91010358658966a9ae79491f15, Apache-2.0.
Adapted to carry integer labels through the approximation and sampling.
-/
module

public import RankOne.Modulate

/-!
# Spreading a labeled family of Fourier coefficients

Apply the quadratic spreading estimates to all positive frequencies at
once. Keep the original label on each new frequency. Truncating the
common modulation costs a prescribed error in the sum over labels, the
quantity needed for rounding.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open OAI.AsymptoticallyMinimalLittlewood
open OAI.AsymptoticallyMinimalLittlewood.Auxiliary
open scoped BigOperators Topology ContDiff ComplexConjugate
open MeasureTheory Filter Finset UnitAddTorus Complex QuadraticTail Spreading

universe uJ
theorem spread {M : ℕ} {p : ℝ} (D : Scheme p M) (hM : 0 < M) {δ : ℝ} (hδ : 0<δ) (hδ20 : δ<1/20)
    (he : 1-δ ≤ D.E) (he' : D.E ≤ 1) :
    Nonempty (LabelPacket M p δ) := by
  classical
  have hδ1 : δ<1 := by linarith
  have hd : 0<1+δ := by linarith
  let n := D.n
  obtain ⟨S,c,hSn,hS,hc,hpoly,htag,heq⟩ := Half.data D (by linarith)
  have hElo := he.trans_eq heq.symm
  have hEhi := heq.trans_le he'
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  let I := ↥S
  have : Nonempty I := ⟨⟨hSn.choose,hSn.choose_spec⟩⟩
  let f : I → (Fin n → ℝ) →ₗ[ℝ] ℝ := fun i ↦ rowForm i.val
  have hf (i : I) : f i≠0 := positive_rowForm_ne_zero (hS i.val i.property)
  have hfp (i j : I) (hij : i≠j) (t : ℝ) : f i≠t • f j :=
    positive_rowForm_nonparallel (hS i.val i.property) (hS j.val j.property)
      (fun h ↦ hij (Subtype.ext h)) t
  obtain ⟨γ,hγ⟩ := Curvature.exists_generic f hf
  let ρ : I → ℝ := fun i ↦ |f i γ|
  have hρ (i : I) : 0<ρ i := abs_pos.mpr (hγ i)
  have hc0 (i : I) : 0<‖c i.val‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (hc i.val i.property))
  obtain ⟨τ,hτ,b,hb,hdet⟩ := Curvature.determinant_tuning f hf hfp
    (fun i ↦ ‖c i.val‖^2/ρ i) (fun i ↦ div_pos (hc0 i) (hρ i)) hδ hδ1
  let β : I → I → ℝ := fun i j ↦ f i (b j)
  have hβ (i j : I) : β i j≠0 := hb i j
  obtain ⟨g,hgs,hgc,⟨α,hα0,hα,hga⟩,hg,hgm⟩ := cutoff_power (D := Fintype.card I) hδ hδ1
  let g' : ℝ → ℂ := fun x ↦ (g x : ℂ)
  have hgs' : ContDiff ℝ ∞ g' := Complex.ofRealCLM.contDiff.comp hgs
  have hgc' : HasCompactSupport g' := hgc.comp_left (g := (Complex.ofReal : ℝ → ℂ)) (by simp)
  have hg' : ∀ x, ‖g' x‖≤1 := by
    intro x
    simpa [g',Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hg x).1] using (hg x).2
  have hga' : tsupport g' ⊆ Set.Icc (-α) α :=
    (tsupport_comp_subset (g := (Complex.ofReal : ℝ → ℂ)) (by simp) g).trans hga
  have hm' : 1-δ < (∫ x : ℝ, ‖g' x‖^2)^(Fintype.card I) := by
    simpa only [g',Complex.norm_real,Real.norm_eq_abs,sq_abs] using hgm
  have hcards : ∀ᶠ B : ℝ in atTop, ∀ i : I,
      ((multiBox B (β i)).card : ℝ)≤(1+δ)*B^(Fintype.card I)*determinant (β i) := by
    rw [Filter.eventually_all]
    exact fun i ↦ multiBox_eventual_card (hβ i) hδ
  have hε : 0<(1+δ)^2-1 := by nlinarith
  have hcoeffs : ∀ᶠ B : ℝ in atTop, ∀ i : I, ∀ u : I → ℤ,
      B^(Fintype.card I)*determinant (β i)*
        ‖∏ j, (∫ x : ℝ, g' x*phase (B*β i j) (u j) x)‖^2 ≤ (1+δ)^2 := by
    rw [Filter.eventually_all]
    intro i
    simpa only [add_sub_cancel] using tensor_coefficient_eventual hgc' hgs' hg' (hβ i) hε
  have hmasses : ∀ᶠ B : ℝ in atTop, ∀ i : I,
      1-2*δ ≤ ∑ u∈multiBox B (β i), ‖∏ j, (∫ x : ℝ, g' x*phase (B*β i j) (u j) x)‖^2 := by
    rw [Filter.eventually_all]
    intro i
    exact ((tensor_mass_tendsto hgc' hgs' hg' hα0.le hα hga' (hβ i)).eventually
      (eventually_gt_nhds (by linarith : 1-2*δ<(∫ x : ℝ, ‖g' x‖^2)^(Fintype.card I)))).mono (fun _ h ↦ h.le)
  let F := fun (l : Fin M) (B : ℝ) (y : Tor n) (z : I → UnitAddCircle) ↦
    ∑ s∈S, select D.tag c l.val s * mFourier s y *
      ∏ j, rowTrunc g' B (rowForm s (b j)) (z j)
  have hbound : ∀ᶠ B : ℝ in atTop, ∀ l : Fin M, ∀ y z,
      ‖F l B y z + conj (F l B y z) -
        (↑(weight g z * coeff p D.R l.val (modulatedPoint b B y z)) : ℂ)‖ ≤ δ/M := by
    rw [Filter.eventually_all]
    intro l
    exact spread_trunc_close S (select D.tag c l.val) (coeff p D.R l.val) (hpoly _ l.isLt)
      hgs hgc hg hα0.le hα hga b (by intro s hs j; exact hb ⟨s,hs⟩ j) (div_pos hδ hMr)
  obtain ⟨B,hBc,hBs,hBm,hBd,hB⟩ :=
    (hcards.and (hcoeffs.and (hmasses.and (hbound.and (eventually_ge_atTop (1:ℝ)))))).exists
  have hB0 : 0<B := lt_of_lt_of_le zero_lt_one hB
  let U (i : I) := multiBox B (β i)
  let Q := (i : I) × ↥(U i)
  let J := Fin n ⊕ I
  let A : Q → J → ℤ := fun q ↦ Sum.elim q.1.val q.2.val
  let T (i : I) (u : I → ℤ) : ℂ := ∏ j, (∫ x : ℝ, g' x*phase (B*β i j) (u j) x)
  let C : Q → ℂ := fun q ↦ c q.1.val*T q.1 q.2.val/(1+δ : ℂ)
  let P : ℝ := B^(Fintype.card I)
  have hP : 0<P := pow_pos hB0 _
  let den : ℝ := τ*P*(1+δ)^3
  have hden : 0<den := by dsimp [den]; positivity
  let v : J → ℝ := Sum.elim (fun k ↦ γ k/den) (fun _ ↦ 0)
  have hcurv (q : Q) : (∑ j, (A q j : ℝ)*v j)=f q.1 γ/den := by
    simp only [J,A,v,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_zero,
      Finset.sum_const_zero,add_zero,← mul_div_assoc,← Finset.sum_div]
    simp only [f,rowForm_apply]
  have hwidth (q : Q) : |∑ j, (A q j : ℝ)*v j|=ρ q.1/den := by
    rw [hcurv,abs_div,abs_of_pos hden]
  have hC (q : Q) : ‖C q‖^2=‖c q.1.val‖^2*‖T q.1 q.2.val‖^2/(1+δ)^2 := by
    dsimp [C]
    rw [norm_div,norm_mul,div_pow,mul_pow]
    norm_cast
    rw [Real.norm_eq_abs,abs_of_pos hd]
  have hsum : (∑ q : Q, ‖C q‖^2)=
      (∑ i : I, ‖c i.val‖^2*(∑ u∈U i, ‖T i u‖^2))/(1+δ)^2 := by
    simp only [Q,Fintype.sum_sigma,hC]
    simp only [← Finset.sum_div,← Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact (Finset.sum_subtype (U i) (fun _ ↦ Iff.rfl) (fun u ↦ ‖T i u‖^2)).symm
  have hElo' : 1-δ≤2*∑ i : I, ‖c i.val‖^2 := by
    simpa only [← Finset.sum_coe_sort S] using hElo
  have hEhi' : 2*∑ i : I, ‖c i.val‖^2≤1 := by
    simpa only [← Finset.sum_coe_sort S] using hEhi
  have helo : (1-3*δ)^2≤2*∑ q : Q, ‖C q‖^2 := by
    have h2 : 0≤1-2*δ := by linarith
    have hterm : (∑ i : I, ‖c i.val‖^2)*(1-2*δ)≤∑ i : I, ‖c i.val‖^2*(∑ u∈U i, ‖T i u‖^2) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hBm i) (sq_nonneg _)
    have he := mul_le_mul_of_nonneg_right hElo' h2
    rw [hsum]
    apply (spread_numeric_energy hδ hδ20).trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith only [hterm,he]) (sq_nonneg _)
  have hwterm (i : I) : ((U i).card : ℝ)*(ρ i/den)≤‖c i.val‖^2/(1+δ) := by
    apply spread_numeric_width hδ hτ hP (hρ i)
    · simpa only [determinant,β,mul_div_assoc] using (hdet i).2
    · exact hBc i
  have hwsum : 2*(∑ q : Q, |∑ j, (A q j : ℝ)*v j|)≤1/(1+δ) := by
    simp only [hwidth,Q,Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,Fintype.card_coe]
    calc
      _ ≤ 2*(∑ i : I, ‖c i.val‖^2/(1+δ)) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ ↦ hwterm i)) (by norm_num)
      _ = (2*∑ i : I, ‖c i.val‖^2)/(1+δ) := by rw [← Finset.sum_div]; ring
      _ ≤ 1/(1+δ) := div_le_div_of_nonneg_right hEhi' hd.le
  let L : Q → ℕ := fun q ↦ D.tag q.1.val
  have hfit (y : J → UnitAddCircle) :
      Fits M p δ (fun l ↦ (∑ q : Q, select L C l q*mFourier (A q) y)+
        conj (∑ q : Q, select L C l q*mFourier (A q) y)) := by
    let z : I → UnitAddCircle := y ∘ Sum.inr
    let x : Tor n := modulatedPoint b B (y ∘ Sum.inl) z
    have h0 : 0 ≤ weight g z := Finset.prod_nonneg (fun j _ ↦ (hg _).1)
    have h1 : weight g z ≤ 1 := Finset.prod_le_one₀ (fun j _ ↦ (hg _).1) (fun j _ ↦ (hg _).2)
    refine ⟨fun i ↦ D.R i x, weight g z/(1+δ), D.dec x, div_nonneg h0 hd.le,
      (div_le_one hd).mpr (by linarith),?_⟩
    apply le_trans (b := ∑ _i ∈ Finset.range M, δ/(M:ℝ))
    swap
    · simp only [sum_const,card_range,nsmul_eq_mul]
      exact le_of_eq (by field_simp)
    apply sum_le_sum
    intro k hk
    let l : Fin M := ⟨k,mem_range.mp hk⟩
    let Z := F l B (y ∘ Sum.inl) z
    have he : (∑ q : Q, select L C l.val q*mFourier (A q) y)=Z/(1+δ : ℂ) := by
      rw [Fintype.sum_sigma]
      have hi (i : I) : (∑ u : U i, select L C l.val ⟨i,u⟩*mFourier (A ⟨i,u⟩) y)=
          (select D.tag c l.val i.val*mFourier i.val (y ∘ Sum.inl)*(∏ j : I, rowTrunc g' B (β i j) (y (Sum.inr j))))/(1+δ : ℂ) := by
        rw [tensor_trunc_expand]
        have hx (u : U i) : select L C l.val ⟨i,u⟩ =
            select D.tag c l.val i.val*T i u.val/(1+δ : ℂ) := by
          simp only [select,L,C]
          split <;> simp
        simp_rw [hx]
        change (∑ u : U i, (select D.tag c l.val i.val*T i u.val/(1+δ : ℂ))*mFourier (Sum.elim i.val u.val) y)=_
        simp only [mFourier_sum_type,Finset.mul_sum,Finset.sum_div]
        rw [← Finset.sum_coe_sort (U i)]
        apply Finset.sum_congr rfl
        intro u _
        dsimp [T, Function.comp_def]
        ring
      simp_rw [hi]
      rw [← Finset.sum_div]
      congr 1
      simpa only [Z,F,z,β,f,Function.comp_apply] using Finset.sum_coe_sort S
        (fun s ↦ select D.tag c l.val s*mFourier s (y ∘ Sum.inl)*∏ j : I, rowTrunc g' B (rowForm s (b j)) (y (Sum.inr j)))
    change ‖(∑ q : Q, select L C l.val q*mFourier (A q) y)+
      conj (∑ q : Q, select L C l.val q*mFourier (A q) y) -
      (↑(weight g z/(1+δ) * coeff p D.R l.val x) : ℂ)‖ ≤ δ/M
    have hq : (↑(weight g z/(1+δ) * coeff p D.R l.val x) : ℂ) =
        (↑(weight g z * coeff p D.R l.val x) : ℂ)/(1+δ:ℂ) := by push_cast; ring
    rw [he,map_div₀,map_add,map_one,conj_ofReal,← add_div,hq,← sub_div,norm_div]
    have he' : ‖(1:ℂ)+(δ:ℂ)‖=1+δ := by
      rw [← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
    rw [he']
    exact (div_le_self (norm_nonneg _) (by linarith : 1≤1+δ)).trans (hBd l (y ∘ Sum.inl) z)
  have hQ : Nonempty Q := by
    let i : I := Classical.choice inferInstance
    have hu : (0 : I → ℤ)∈U i := by
      simp only [U,multiBox,Fintype.mem_piFinset,Pi.zero_apply,mem_box,Int.cast_zero,abs_zero]
      intro j
      positivity
    exact ⟨⟨i,⟨0,hu⟩⟩⟩
  refine ⟨⟨Q,J,inferInstance,inferInstance,hQ,⟨A,C,v,?_,?_,L,(fun q ↦ htag _ q.1.property),hfit,helo,?_,?_,?_⟩⟩⟩
  · intro q hz
    apply primitive_ne_zero (positive_primitive (hS q.1.val q.1.property))
    funext k
    exact congrFun hz (Sum.inl k)
  · rintro ⟨s,u⟩ ⟨t,w⟩ hne a ha
    have hh := positive_parallel_eq (hS s.val s.property) (hS t.val t.property)
      (fun k ↦ ha (Sum.inl k))
    have hst : s=t := Subtype.ext hh.1
    subst t
    have huw : u=w := by
      apply Subtype.ext
      funext j
      have hj := ha (Sum.inr j)
      change (u.val j : ℝ)=a*(w.val j : ℝ) at hj
      rw [hh.2,one_mul] at hj
      exact_mod_cast hj
    exact hne (by rw [huw])
  · intro q
    rw [hcurv]
    exact div_ne_zero (hγ q.1) hden.ne'
  · apply hwsum.trans_lt
    exact (div_lt_one hd).mpr (by linarith)
  · intro q
    rw [hC,hwidth]
    apply spread_numeric_coefficient hδ hδ1 hτ hP (hρ q.1) (sq_nonneg _) (sq_nonneg _)
    · simpa only [determinant,β,mul_div_assoc] using (hdet q.1).1
    · exact hBs q.1 q.2.val

end RankOne
