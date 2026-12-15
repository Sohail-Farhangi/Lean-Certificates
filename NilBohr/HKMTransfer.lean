module

public import NilBohr.HKMStructureGroup

/-!
# Bounded real cocycles over a minimal homeomorphism

A compact skew-product argument proves the Gottschalk–Hedlund theorem.
A single invariant mean on continuous functions normalizes the solutions
so that linear relations among cocycles hold exactly for their transfers.
-/

@[expose] public section

namespace NilBohr.HKM

open Set Function Filter FiberRecurrence
open scoped Topology

variable {X : Type} [TopologicalSpace X]

private theorem compact_minimal {Z : Type} [TopologicalSpace Z] [T2Space Z]
    (T : Z → Z) (K : Set Z) (hc : IsCompact K) (hne : K.Nonempty)
    (hm : MapsTo T K K) :
    ∃ M : Set Z, M ⊆ K ∧ IsCompact M ∧ M.Nonempty ∧ MapsTo T M M ∧
      ∀ L : Set Z, IsClosed L → L.Nonempty → MapsTo T L L → L ⊆ M → L = M := by
  let family := {L : Set Z | IsCompact L ∧ L.Nonempty ∧ MapsTo T L L}
  have hchain : ∀ c ⊆ family, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ L ∈ family, ∀ B ∈ c, L ⊆ B := by
    intro c hsub hchain hne'
    let : Nonempty c := hne'.coe_sort
    have hcl := isClosed_sInter (fun _ ht => (show IsCompact _ from (hsub ht).1).isClosed)
    obtain ⟨B,hB⟩ := hne'
    refine ⟨⋂₀ c, ⟨(hsub hB).1.of_isClosed_subset hcl (sInter_subset_of_mem hB), ?_, ?_⟩,
      fun _ ht => sInter_subset_of_mem ht⟩
    · have hdir : DirectedOn (· ⊇ ·) c := by
        intro A hA B hB
        by_cases h : A = B
        · subst B
          exact ⟨A, hA, Subset.rfl, Subset.rfl⟩
        rcases hchain hA hB h with h | h
        · exact ⟨A, hA, Subset.rfl, h⟩
        · exact ⟨B, hB, h, Subset.rfl⟩
      exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        hdir (fun _ ht => (hsub ht).2.1)
        (fun _ ht => (hsub ht).1) (fun _ ht => (hsub ht).1.isClosed)
    · intro x hx
      exact mem_sInter.mpr fun L hL => (hsub hL).2.2 (mem_sInter.mp hx L hL)
  obtain ⟨M, hMK, hM⟩ := zorn_superset_nonempty family hchain K ⟨hc, hne, hm⟩
  exact ⟨M, hMK, hM.prop.1, hM.prop.2.1, hM.prop.2.2,
    fun _ hL hLne hLT hLM => hM.eq_of_subset
      ⟨hM.prop.1.of_isClosed_subset hL hLM, hLne, hLT⟩ hLM⟩

variable [CompactSpace X] [T2Space X] [Nonempty X] {T : X ≃ₜ X}

/-- Gottschalk–Hedlund for an additive cocycle over the powers of T. -/
theorem bounded_transfer (hm : ForwardMinimal T)
    (a : ℤ → X → ℝ) (hc : ∀ n, Continuous (a n))
    (ha : ∀ m n x, a (m+n) x = a m x + a n ((T ^ m) x))
    (B : ℝ) (hb : ∀ n x, |a n x| ≤ B) :
    ∃ f : X → ℝ, Continuous f ∧ (∀ x, |f x| ≤ B) ∧
      ∀ n x, a n x = f ((T ^ n) x) - f x := by
  let x₀ := Classical.arbitrary X
  let S := fun p : X × ℝ => (T p.1,p.2 + a 1 p.1)
  have hS : Continuous S := (T.continuous.comp continuous_fst).prodMk
    (continuous_snd.add ((hc 1).comp continuous_fst))
  let K := closure (range fun n : ℤ => ((T ^ n) x₀, a n x₀))
  have hsub : K ⊆ (univ : Set X) ×ˢ Icc (-B) B := by
    apply closure_minimal _ (isClosed_univ.prod isClosed_Icc)
    rintro _ ⟨n,rfl⟩
    exact ⟨mem_univ _,abs_le.mp (hb _ _)⟩
  have hK : IsCompact K :=
    (isCompact_univ.prod isCompact_Icc).of_isClosed_subset isClosed_closure hsub
  have hKS : MapsTo S K K := by
    apply MapsTo.closure _ hS
    rintro _ ⟨n,rfl⟩
    refine ⟨n+1,Prod.ext ?_ (ha n 1 x₀)⟩
    change (T ^ (n+1)) x₀ = T ((T ^ n) x₀)
    rw [add_comm n, zpow_add, Homeomorph.mul_apply, zpow_one]
  obtain ⟨M,hM,hMc,hMn,hMs,hmin⟩ :=
    compact_minimal S K hK (range_nonempty _).closure hKS
  have hsingle (x : X) (u v : ℝ) (hu : (x,u) ∈ M) (hv : (x,v) ∈ M) : u = v := by
    let c := v-u
    let g := fun p : X × ℝ => (p.1,p.2 + c)
    have hg : Continuous g := continuous_fst.prodMk (continuous_snd.add continuous_const)
    have hn : (M ∩ g ⁻¹' M).Nonempty := by
      refine ⟨(x,u),hu,?_⟩
      change (x,u + (v-u)) ∈ M
      rwa [add_sub_cancel]
    have he : M ∩ g ⁻¹' M = M := by
      refine hmin _ (hMc.isClosed.inter (hMc.isClosed.preimage hg)) hn ?_ inter_subset_left
      rintro ⟨x,t⟩ ⟨ht,hg'⟩
      have hh : g (S (x,t)) = S (g (x,t)) := by simp [g,S,add_right_comm]
      exact ⟨hMs ht, show g (S (x,t)) ∈ M from hh.symm ▸ hMs hg'⟩
    have hgM : MapsTo g M M := fun _ hm => (show _ ∈ M ∩ g ⁻¹' M from he.symm ▸ hm).2
    obtain ⟨p,hp,hmax⟩ := hMc.exists_isMaxOn hMn (continuous_snd (X := X) (Y := ℝ)).continuousOn
    obtain ⟨q,hq,hmin⟩ := hMc.exists_isMinOn hMn (continuous_snd (X := X) (Y := ℝ)).continuousOn
    have hmax' : p.2 + (v-u) ≤ p.2 := hmax (hgM hp)
    have hmin' : q.2 ≤ q.2 + (v-u) := hmin (hgM hq)
    linarith
  have hcover (x : X) : ∃ t, (x,t) ∈ M := by
    obtain ⟨p,hp⟩ := hMn
    have hproj : MapsTo T (Prod.fst '' M) (Prod.fst '' M) := by
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨_,hMs hz,rfl⟩
    have hx : x ∈ Prod.fst '' M := minimal_image_subset hm id continuous_id _
      (hMc.image continuous_fst).isClosed p.1 (fun n => hproj.iterate n ⟨p,hp,rfl⟩) x
    obtain ⟨⟨y,t⟩,hh,hxy⟩ := hx
    exact ⟨t,(show y=x from hxy) ▸ hh⟩
  choose f hf using hcover
  have hfc : Continuous f := by
    rw [continuous_iff_isClosed]
    intro A hA
    have he : f ⁻¹' A = Prod.fst '' (M ∩ Prod.snd ⁻¹' A) := by
      ext x
      constructor
      · exact fun h => ⟨(x,f x),⟨hf x,h⟩,rfl⟩
      · rintro ⟨⟨y,t⟩,⟨hyt,ht⟩,rfl⟩
        change f y ∈ A
        rw [← hsingle y t (f y) hyt (hf y)]
        exact ht
    rw [he]
    exact ((hMc.inter_right (hA.preimage continuous_snd)).image continuous_fst).isClosed
  have hstep (x) : f (T x) = f x + a 1 x := hsingle _ _ _ (hf _) (hMs (hf x))
  refine ⟨f,hfc,fun x => abs_le.mpr (hsub (hM (hf x))).2,?_⟩
  have hnat (n : ℕ) (x : X) : a n x = f ((T ^ (n : ℤ)) x) - f x := by
    induction n with
    | zero =>
      have hh := ha 0 0 x
      simp at hh ⊢
      exact hh
    | succ n ih =>
      rw [Nat.cast_succ,ha,ih,add_comm (n : ℤ) 1, zpow_add, Homeomorph.mul_apply,zpow_one,hstep]
      ring
  intro n x
  cases n with
  | ofNat n => exact hnat n x
  | negSucc n =>
    have he := ha (Int.negSucc n) ((n+1 : ℕ) : ℤ) x
    rw [show Int.negSucc n + ((n+1 : ℕ) : ℤ) = 0 by omega,hnat (n+1),zpow_zpow_apply,
      show ((n+1 : ℕ) : ℤ) + Int.negSucc n = 0 by omega] at he
    have h0 : a 0 x = 0 := by simpa using hnat 0 x
    rw [h0,zpow_zero,Homeomorph.one_apply] at he
    linarith


noncomputable section

/-- Average along an orbit segment starting at x. -/
def orbitMean (T : X ≃ₜ X) (x : X) (f : X → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, f (T^[i] x)) / (n : ℝ)

def centeringFilter : Ultrafilter ℕ := Ultrafilter.of atTop

/-- All transfers will be normalized using the same base point and ultrafilter. -/
def Centered (T : X ≃ₜ X) (x : X) (f : X → ℝ) : Prop :=
  Tendsto (orbitMean T x f) (centeringFilter : Filter ℕ) (𝓝 0)

private theorem center_pos :
    ∀ᶠ n in (centeringFilter : Filter ℕ), 0 < n :=
  (eventually_gt_atTop 0).filter_mono (Ultrafilter.of_le _)

omit [CompactSpace X] [T2Space X] [Nonempty X] in
private theorem orbitMean_sub_const (x : X) (f : X → ℝ) (c : ℝ)
    (n : ℕ) (hn : 0 < n) :
    orbitMean T x (fun y => f y - c) n = orbitMean T x f n - c := by
  rw [orbitMean,Finset.sum_sub_distrib,sub_div,orbitMean,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,mul_comm (n : ℝ),mul_div_cancel_right₀ _ (by positivity : (n : ℝ) ≠ 0)]

variable {x : X} {f g : X → ℝ}

omit [CompactSpace X] [T2Space X] [Nonempty X] in
theorem Centered.add (hf : Centered T x f) (hg : Centered T x g) :
    Centered T x (fun y => f y + g y) := by
  have h := Tendsto.add hf hg
  rw [zero_add] at h
  exact h.congr' (Eventually.of_forall fun _ => by simp [orbitMean,Finset.sum_add_distrib,add_div])

omit [CompactSpace X] [T2Space X] [Nonempty X] in
theorem Centered.sub (hf : Centered T x f) (hg : Centered T x g) :
    Centered T x (fun y => f y - g y) := by
  have h := Tendsto.sub hf hg
  rw [sub_zero] at h
  exact h.congr' (Eventually.of_forall fun _ => by simp [orbitMean,Finset.sum_sub_distrib,sub_div])

omit [CompactSpace X] [T2Space X] [Nonempty X] in
theorem Centered.step_iff (B : ℝ) (hb : ∀ y, |f y| ≤ B) :
    Centered T x (fun y => f (T y)) ↔ Centered T x f := by
  have hdelta : Centered T x (fun y => f (T y) - f y) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    have hu : Tendsto (fun n : ℕ => 2 * B / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hu.mono_left (Ultrafilter.of_le _)) (fun _ => abs_nonneg _) ?_
    intro n
    have hsum := (Finset.sum_range_succ (fun i => f (T^[i] x)) n).symm.trans
      (Finset.sum_range_succ' (fun i => f (T^[i] x)) n)
    simp only [iterate_succ_apply',iterate_zero_apply] at hsum
    have he : (∑ i ∈ Finset.range n, (f (T (T^[i] x)) - f (T^[i] x))) = f (T^[n] x) - f x := by
      rw [Finset.sum_sub_distrib]
      linarith
    change |orbitMean T x (fun y => f (T y) - f y) n| ≤ 2 * B / (n : ℝ)
    rw [orbitMean,he,abs_div,abs_of_nonneg (by positivity : 0 ≤ (n : ℝ))]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
      ((add_le_add (hb _) (hb _)).trans (by linarith))) (by positivity)
  constructor
  · intro h
    simpa only [sub_sub_cancel] using h.sub hdelta
  · intro h
    simpa only [sub_add_cancel] using hdelta.add h

omit [CompactSpace X] [T2Space X] [Nonempty X] in
theorem Centered.shift (hf : Centered T x f) (B : ℝ) (hb : ∀ y, |f y| ≤ B) (k : ℤ) :
    Centered T x (fun y => f ((T ^ k) y)) := by
  have hsucc (n : ℤ) : Centered T x (fun y => f ((T ^ (n+1)) y)) ↔
      Centered T x (fun y => f ((T ^ n) y)) := by
    simp only [zpow_add,Homeomorph.mul_apply,zpow_one]
    exact Centered.step_iff (T := T) (x := x) (f := fun y => f ((T ^ n) y)) B (fun _ => hb _)
  refine Int.induction_on k (by simpa) (fun _ ih => (hsucc _).mpr ih) ?_
  intro n ih
  refine (hsucc _).mp ?_
  simpa using ih

omit [CompactSpace X] [T2Space X] [Nonempty X] in
theorem Centered.unique (hm : ForwardMinimal T) (hf : Centered T x f) (hg : Centered T x g)
    (hfc : Continuous f) (hgc : Continuous g)
    (he : ∀ y, f (T y) - f y = g (T y) - g y) : f = g := by
  have hstep (y : X) : f (T y) - g (T y) = f y - g y := by linarith [he y]
  have hnat (n : ℕ) : f (T^[n] x) - g (T^[n] x) = f x - g x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',hstep,ih]
  have hmean : Tendsto (orbitMean T x (fun y => f y - g y)) (centeringFilter : Filter ℕ)
      (𝓝 (f x - g x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [center_pos] with n hn
    simp only [orbitMean,hnat,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    rw [mul_comm (n : ℝ),mul_div_cancel_right₀ _ (by positivity : (n : ℝ) ≠ 0)]
  have hx := tendsto_nhds_unique hmean (hf.sub hg)
  funext y
  exact sub_eq_zero.mp (minimal_image_subset hm (fun z => f z - g z) (hfc.sub hgc) {0}
    isClosed_singleton x (fun n => (hnat n).trans hx) y)

theorem normalized_transfer (hm : ForwardMinimal T) (x : X)
    (a : ℤ → X → ℝ) (hc : ∀ n, Continuous (a n))
    (ha : ∀ m n x, a (m+n) x = a m x + a n ((T ^ m) x))
    (B : ℝ) (hb : ∀ n x, |a n x| ≤ B) :
    ∃ f : X → ℝ, Continuous f ∧ Centered T x f ∧ (∀ x, |f x| ≤ 2 * B) ∧
      ∀ n x, a n x = f ((T ^ n) x) - f x := by
  obtain ⟨f,hfc,hf,h⟩ := bounded_transfer hm a hc ha B hb
  have hmem : (centeringFilter.map (orbitMean T x f) : Filter ℝ) ≤ 𝓟 (Icc (-B) B) := by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    apply center_pos.mono
    intro n hn
    apply abs_le.mp
    rw [orbitMean,abs_div,abs_of_pos (by positivity : 0 < (n : ℝ)),div_le_iff₀ (by positivity)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum (s := Finset.range n) (fun i _ => hf (T^[i] x))).trans
      (by simp [mul_comm])
  obtain ⟨c,hc',hc''⟩ := isCompact_Icc.ultrafilter_le_nhds _ hmem
  rw [Ultrafilter.coe_map] at hc''
  have hmean : Tendsto (orbitMean T x f) (centeringFilter : Filter ℕ) (𝓝 c) := hc''
  refine ⟨fun y => f y - c,hfc.sub continuous_const,?_,?_,?_⟩
  · have hzero := hmean.sub (tendsto_const_nhds (x := c))
    rw [sub_self] at hzero
    exact hzero.congr' (center_pos.mono fun n hn => (orbitMean_sub_const _ _ c n hn).symm)
  · intro y
    exact (abs_sub _ _).trans ((add_le_add (hf y) (abs_le.mpr hc')).trans (by linarith))
  · intro n y
    rw [h]
    ring

end

end NilBohr.HKM
