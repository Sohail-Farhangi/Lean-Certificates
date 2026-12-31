module

public import PMix.ScheduleCounts

/-! # Deterministic exhaustion of windows (§6.3)

On each positive-length window there is either a comparable sparse prefix,
a long forced prefix with a long forced past, or a short arbitrary prefix
followed by a long forced run and preceded by a sparse block. This only uses
the geometry and counting bounds of §6.1, not the frequency tests.
-/

@[expose] public section

open Finset
open scoped Classical

namespace PMix.Schedule

/-- Numerical choices needed for the window argument. -/
structure WindowParameters (δ c ζ ζ₀ δ₁ : ℝ) (T : ℕ) : Prop where
  delta_nonneg : 0 ≤ δ
  c_pos : 0 < c
  c_le : c ≤ 1
  zeta_pos : 0 < ζ
  zeta_le : ζ ≤ 1
  depth_pos : 0 < ζ₀
  sparse : δ < c / 2
  shorter : δ < c^2 * ζ / 2
  initial : δ * ((T : ℝ) + 2) < 1
  extended : ζ₀ + δ * ((T : ℝ) + 2) < δ₁

/-- In each alternative the retained test length is at least a fixed
positive fraction of the original length, independently of its start.
The third alternative includes the required one-step clearance at zero. -/
inductive WindowCase (D : ℕ → ℕ) (R : Set (ℕ × ℕ)) (c ζ ζ₀ δ₁ : ℝ) (T s n : ℕ) : Prop
  | sparse (k : ℕ) (hk : k ≤ n) (hlarge : c * ζ / 2 * n ≤ (k : ℝ))
      (hcount : ((sites dyadic D R s k).card : ℝ) ≤ c * k)
  | deep (h m : ℕ) (hm : m ≤ n) (hlarge : c / 2 * n ≤ (m : ℝ))
      (hdepth : ζ₀ * m ≤ (h : ℝ)) (hpast : h ≤ s)
      (hrun : ∀ u, s - h ≤ u → u < s + m → forced dyadic D R u)
  | entering (p m : ℕ) (hm : p + m ≤ n) (hlarge : c / 2 * n ≤ (m : ℝ))
      (hshort : (p : ℝ) ≤ ζ * m) (hstart : T*m + 1 ≤ s)
      (hpast : ((sites dyadic D R (s-T*m) (T*m)).card : ℝ) < δ₁ * m)
      (hrun : ∀ u, s + p ≤ u → u < s + p + m → forced dyadic D R u)

variable {δ c ζ ζ₀ δ₁ : ℝ} {C T s n m p : ℕ}
  {D : ℕ → ℕ} {R : Set (ℕ × ℕ)} {q : ℕ × ℕ}

private theorem card_split {u v a b : ℕ}
    (hu : u ≤ v) (ha : a ≤ b) (hle : a ≤ u) (hhi : v ≤ b) :
    (sites dyadic D R u (v-u)).card ≤
      (sites dyadic D R a (b-a) \ run dyadic D q).card +
      (Ico (max u (start D q)) (min v (start D q + dyadic q.1))).card := by
  rw [← card_sdiff_add_card_inter (sites dyadic D R u (v-u)) (run dyadic D q)]
  refine Nat.add_le_add (card_le_card ?_) (card_le_card ?_)
  · intro j hj
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hj
    obtain ⟨h,hf⟩ := mem_filter.mp hs
    have hi := mem_Ico.mp h
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr (by omega),hf⟩,hn⟩
  · intro j hj
    obtain ⟨hs,hr⟩ := mem_inter.mp hj
    have hi := mem_Ico.mp (mem_filter.mp hs).1
    have hi' := mem_Ico.mp hr
    exact mem_Ico.mpr (by omega)

private theorem block_in_sites {a b j : ℕ} (hq : q ∈ R)
    (ha : a ≤ j) (hb : j + m ≤ a + b) (h₁ : start D q ≤ j)
    (h₂ : j + m ≤ start D q + dyadic q.1) :
    Ico j (j+m) ⊆ sites dyadic D R a b := by
  intro t ht
  have hw := mem_Ico.mp ht
  exact mem_filter.mpr ⟨mem_Ico.mpr (by omega), q, hq, by omega, by omega⟩

/-- In an enlarged window containing a long enough segment of a selected
run, the run discarded by the moving-window estimate has to be that run. -/
private theorem Sparse.discard (H : Sparse δ C D R)
    {a b j : ℕ} (hq : q ∈ R) (ha : a ≤ j) (hb : j + m ≤ a + b)
    (h₁ : start D q ≤ j) (h₂ : j + m ≤ start D q + dyadic q.1)
    (hm : δ * b < (m : ℝ)) :
    ((sites dyadic D R a b \ run dyadic D q).card : ℝ) ≤ δ * b := by
  have hsub := block_in_sites hq ha hb h₁ h₂
  rcases H.window a b with he | ⟨r,hr,_,hcost⟩
  · have hzero := card_le_card hsub
    rw [he, card_empty, Nat.card_Ico, Nat.add_sub_cancel_left] at hzero
    have hz : δ * b ≥ 0 := by
      have hi := H.initial b
      exact (Nat.cast_nonneg _).trans hi
    exact (hm.not_ge ((Nat.cast_nonpos.mpr (Nat.eq_zero_of_le_zero hzero)).trans hz)).elim
  by_cases heq : q = r
  · rwa [heq]
  have hmem := ((mem_hits dyadic_pos dyadic_growth H.size).mp hr).1
  have hsep := H.separated hq hmem heq
  unfold Separated at hsep
  have hdis : Ico j (j+m) ⊆ sites dyadic D R a b \ run dyadic D r := by
    intro t ht
    have hw := mem_Ico.mp ht
    refine mem_sdiff.mpr ⟨hsub ht, fun h => ?_⟩
    have hv := mem_Ico.mp h
    omega
  have hcard := card_le_card hdis
  rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hcard
  exact (hm.not_ge ((Nat.cast_le.mpr hcard).trans hcost)).elim

private theorem WindowParameters.short_cost (P : WindowParameters δ c ζ ζ₀ δ₁ T)
    (hm : 0 < m) (hp : p ≤ m) :
    δ * ((↑(T*m+(p+m)) : ℝ)) < (m : ℝ) ∧
      ζ₀ * m + δ * ((↑(T*m+(p+m)) : ℝ)) < δ₁ * m := by
  have hlen : (↑(T*m+(p+m)) : ℝ) ≤ ((T : ℝ)+2) * m := by
    exact_mod_cast (show T*m+(p+m) ≤ (T+2)*m by rw [Nat.add_mul]; omega)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h := mul_le_mul_of_nonneg_left hlen P.delta_nonneg
  rw [← mul_assoc] at h
  have h₁ := mul_lt_mul_of_pos_right P.initial hm'
  have h₂ := mul_lt_mul_of_pos_right P.extended hm'
  rw [one_mul] at h₁
  rw [add_mul] at h₂
  exact ⟨h.trans_lt h₁,(add_le_add le_rfl h).trans_lt h₂⟩

/-- The forced past is sparse when the current run is entered shortly
after the start, or the window starts only a short way into that run. -/
private theorem Sparse.entering_case (H : Sparse δ C D R)
    (P : WindowParameters δ c ζ ζ₀ δ₁ T) (hq : q ∈ R) (hm : 0 < m)
    (hsize : p + m ≤ n) (hbig : c / 2 * n ≤ (m : ℝ))
    (h₁ : start D q ≤ s+p) (h₂ : s+p+m ≤ start D q + dyadic q.1)
    (hshort : (p : ℝ) ≤ ζ * m)
    (hshallow : ((s - start D q : ℕ) : ℝ) < ζ₀*m) :
    WindowCase D R c ζ ζ₀ δ₁ T s n := by
  have hp : p ≤ m := Nat.cast_le.mp (hshort.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) P.zeta_le))
  obtain ⟨hcost,htotal⟩ := P.short_cost hm hp
  have hstart : T*m+1 ≤ s := by
    by_contra! hs
    have hsub := block_in_sites (D := D) (m := m) hq (a := 0) (b := T*m+(p+m))
      (Nat.zero_le _) (by omega) h₁ h₂
    have hc := card_le_card hsub
    rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hc
    exact hcost.not_ge ((Nat.cast_le.mpr hc).trans (H.initial _))
  have hsmall := H.discard (a := s-T*m) hq (by omega) (by omega) h₁ h₂ hcost
  refine .entering p m hsize hbig hshort hstart ?_ ?_
  · let a := s-T*m
    have hbox : a + T*m = s := by unfold a; omega
    have hcard := card_split (D := D) (R := R) (q := q) (u := a) (v := a+T*m)
      (a := a) (b := a + (T*m+(p+m))) (by omega) (by omega) le_rfl (by omega)
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.card_Ico] at hcard
    have hlim : (sites dyadic D R a (T*m)).card ≤
        (sites dyadic D R a (T*m+(p+m)) \ run dyadic D q).card + (s - start D q) := by
      refine hcard.trans (Nat.add_le_add_left ?_ _)
      omega
    have hreal := Nat.cast_le (α := ℝ) |>.mpr hlim
    rw [Nat.cast_add] at hreal
    rw [add_comm] at htotal
    exact hreal.trans_lt ((add_lt_add_of_le_of_lt hsmall hshallow).trans htotal)
  · intro u hu hu'
    exact ⟨q,hq,by omega,by omega⟩

/-- Every positive-length window falls under one of the three tests of
§6.3. All constants are uniform in the start and length of the window. -/
theorem Sparse.window_cases (H : Sparse δ C D R) (P : WindowParameters δ c ζ ζ₀ δ₁ T)
    (s n : ℕ) (hn : 0 < n) : WindowCase D R c ζ ζ₀ δ₁ T s n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hfew : ((sites dyadic D R s n).card : ℝ) ≤ c * n
  · refine .sparse n le_rfl ?_ hfew
    have hle : c * ζ ≤ 1 := (mul_le_of_le_one_right P.c_pos.le P.zeta_le).trans P.c_le
    exact mul_le_of_le_one_left hn'.le (by linarith)
  have hmany := lt_of_not_ge hfew
  obtain ⟨q,hq,_,hrest⟩ := (H.window s n).resolve_left (by
    intro hzero
    apply hfew
    rw [hzero, card_empty, Nat.cast_zero]
    exact (mul_pos P.c_pos hn').le)
  obtain ⟨hqR,hleft,hright⟩ := (mem_hits dyadic_pos dyadic_growth H.size).mp hq
  let p := start D q - s
  let m := min (s+n) (start D q + dyadic q.1) - (s+p)
  have hpmax : max s (start D q) = s+p := by unfold p; omega
  have h₁ : start D q ≤ s+p := by omega
  have hm : 0 < m := by
    have hlen := dyadic_pos q.1
    unfold m
    omega
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsize : p+m ≤ n := by unfold m; omega
  have h₂ : s+p+m ≤ start D q + dyadic q.1 := by unfold m; omega
  have hbig : c / 2 * n ≤ (m : ℝ) := by
    have hcard := card_split (D := D) (R := R) (q := q) (u := s) (v := s+n)
      (a := s) (b := s+n) (by omega) (by omega) le_rfl le_rfl
    rw [Nat.add_sub_cancel_left, Nat.card_Ico, hpmax] at hcard
    change (sites dyadic D R s n).card ≤ (sites dyadic D R s n \ run dyadic D q).card + m at hcard
    have hreal := Nat.cast_le (α := ℝ) |>.mpr hcard
    rw [Nat.cast_add] at hreal
    have hsmall := mul_lt_mul_of_pos_right P.sparse hn'
    linarith
  rcases le_or_gt (p : ℝ) (ζ * m) with hshort | hlong
  · rcases le_or_gt (ζ₀ * m) ((s - start D q : ℕ) : ℝ) with hdeep | hshallow
    · have hpos := (mul_pos P.depth_pos hm').trans_le hdeep
      have hbefore : start D q < s := Nat.sub_pos_iff_lt.mp (Nat.cast_pos.mp hpos)
      have hzero : p = 0 := Nat.sub_eq_zero_of_le hbefore.le
      refine .deep (s - start D q) m (by omega) hbig hdeep (Nat.sub_le _ _) ?_
      intro u hu hu'
      exact ⟨q,hqR,by omega,by omega⟩
    · exact H.entering_case P hqR hm hsize hbig h₁ h₂ hshort hshallow
  · have hp : 0 < p := Nat.cast_pos.mp ((mul_pos P.zeta_pos hm').trans hlong)
    have hstart : s+p = start D q := by unfold p at *; omega
    have hpbig : c * ζ / 2 * n ≤ (p : ℝ) := calc
      _ = ζ * (c / 2 * n) := by ring
      _ ≤ ζ * (m : ℝ) := mul_le_mul_of_nonneg_left hbig P.zeta_pos.le
      _ ≤ (p : ℝ) := hlong.le
    refine .sparse p (by omega) hpbig ?_
    have hsub : sites dyadic D R s p ⊆ sites dyadic D R s n \ run dyadic D q := by
      intro j hj
      obtain ⟨hx,hf⟩ := mem_filter.mp hj
      have hw := mem_Ico.mp hx
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr (by omega),hf⟩,fun h => ?_⟩
      have hjq := mem_Ico.mp h
      omega
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans (hrest.trans ?_)
    calc
      δ * n ≤ c^2 * ζ / 2 * n := mul_le_mul_of_nonneg_right P.shorter.le hn'.le
      _ = c * (c * ζ / 2 * n) := by ring
      _ ≤ c * p := mul_le_mul_of_nonneg_left hpbig P.c_pos.le

/-- The simultaneous inequalities allow arbitrarily small positive
densities. The hypothesis on the depth threshold here only needs
`ζ₀ < δ₁`; the manuscript takes `ζ₀ < δ₁ / 2`. -/
theorem exists_window_parameters (T : ℕ) (hc : 0 < c) (hc' : c ≤ 1)
    (hz : 0 < ζ) (hz' : ζ ≤ 1) (h₀ : 0 < ζ₀) (h₁ : ζ₀ < δ₁)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ WindowParameters δ c ζ ζ₀ δ₁ T := by
  have ht : 0 < (T : ℝ) + 2 := by positivity
  let bound := min ε (min (c/2) (min (c^2*ζ/2)
    (min (1/((T : ℝ)+2)) ((δ₁-ζ₀)/((T : ℝ)+2)))))
  have hbound : 0 < bound := by
    have hh : 0 < δ₁ - ζ₀ := sub_pos.mpr h₁
    unfold bound
    positivity
  obtain ⟨δ,hδ,hb⟩ := exists_between hbound
  simp only [bound, lt_min_iff, lt_div_iff₀ ht] at hb
  obtain ⟨hε',hsmall,hshort,hi,he⟩ := hb
  exact ⟨δ,hδ,hε',hδ.le,hc,hc',hz,hz',h₀,hsmall,hshort,hi,by linarith⟩

/-- A common size cutoff in the two sparse tests and in the test on
entering a forced run costs only a lower cutoff on the whole window. -/
theorem WindowParameters.threshold (P : WindowParameters δ c ζ ζ₀ δ₁ T) (K : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ l : ℕ, (c * ζ / 2 * n ≤ (l : ℝ) ∨ c / 2 * n ≤ (l : ℝ)) →
      K ≤ l := by
  have hpos := P.c_pos
  have hz := P.zeta_pos
  have hscale : 0 < c * ζ / 2 := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt ((K : ℝ) / (c * ζ / 2))
  refine ⟨N, fun n hn l hl => ?_⟩
  have hbase : (K : ℝ) ≤ c * ζ / 2 * n := by
    rw [mul_comm, ← div_le_iff₀ hscale]
    exact hN.le.trans (Nat.cast_le.mpr hn)
  apply Nat.cast_le (α := ℝ) |>.mp
  refine hbase.trans (hl.elim id fun h => ?_)
  have hle : c * ζ / 2 ≤ c / 2 :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right hpos.le P.zeta_le) (by norm_num)
  exact (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)).trans h

end PMix.Schedule
