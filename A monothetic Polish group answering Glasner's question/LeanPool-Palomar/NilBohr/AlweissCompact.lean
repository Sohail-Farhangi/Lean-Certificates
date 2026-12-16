module

public import NilBohr.AlweissPrefix

/-!
# Compactness for bounded special generalized polynomial families

At a witness for a limiting test we ask that every internal expression
avoid half-integer ties. This makes evaluation continuous there. We can
then obtain one finite bound on all witness times for all the bounded
families at a stage.
-/

@[expose] public section
noncomputable section
namespace NilBohr.Alweiss
open Filter Topology

/-- All proper tails of this expression are strictly closer than 1/2
to their respective nearest integers. -/
def Safe : SpecialGP → ℕ → Prop
  | .atom _ _ _, _ => True
  | .nest _ _ _ P, d => Safe P d ∧ integerDistance (P.eval d) < 1 / 2

theorem eventually_round {x : ℝ} (hx : integerDistance x < 1 / 2) :
    ∀ᶠ y in 𝓝 x, round y = round x := by
  have h := abs_lt.mp hx
  filter_upwards [lt_mem_nhds (show (round x : ℝ) - 1 / 2 < x by linarith),
    gt_mem_nhds (show x < (round x : ℝ) + 1 / 2 by linarith)] with y hy hy'
  exact round_eq_iff.mpr ⟨le_of_lt hy, hy'⟩

theorem limit_coeff (f : Ultrafilter ℕ) (a : ℕ → ℝ) (k : ℕ)
    (h : ∀ᶠ n in (f : Filter ℕ), ⌈|a n|⌉₊ ≤ k) :
    ∃ x : ℝ, ⌈|x|⌉₊ ≤ k ∧ Tendsto a f (𝓝 x) := by
  have hmem : (f.map a : Filter ℝ) ≤ 𝓟 (Set.Icc (-(k : ℝ)) k) := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    exact h.mono fun n hn => abs_le.mp (Nat.ceil_le.mp hn)
  obtain ⟨x, hx, hx'⟩ := isCompact_Icc.ultrafilter_le_nhds _ hmem
  rw [Ultrafilter.coe_map] at hx'
  exact ⟨x, Nat.ceil_le.mpr (abs_le.mpr hx), hx'⟩

theorem limit_integer (f : Ultrafilter ℕ) (w : ℕ → ℕ) (k : ℕ)
    (h : ∀ᶠ n in (f : Filter ℕ), 0 < w n ∧ w n ≤ k) :
    ∃ j : ℕ, 0 < j ∧ j ≤ k ∧ ∀ᶠ n in (f : Filter ℕ), w n = j := by
  have h' : ∃ᶠ n in (f : Filter ℕ), ∃ j ∈ Set.Icc 1 k, w n = j :=
    (h.mono fun n hn => ⟨w n, hn, rfl⟩).frequently
  obtain ⟨j, hj, hj'⟩ := (frequently_exists_finite (Set.finite_Icc _ _)).mp h'
  exact ⟨j, hj.1, hj.2, Ultrafilter.frequently_iff_eventually.mp hj'⟩

def lead : SpecialGP → ℝ
  | .atom a _ _ | .nest a _ _ _ => a

def exponent : SpecialGP → ℕ
  | .atom _ w _ | .nest _ w _ _ => w

def suffix : SpecialGP → SpecialGP
  | .atom a w h => .atom a w h
  | .nest _ _ _ P => P

def terminal : SpecialGP → Prop
  | .atom _ _ _ => True
  | .nest _ _ _ _ => False

theorem compact_single (f : Ultrafilter ℕ) (k : ℕ) (P : ℕ → SpecialGP)
    (h : ∀ᶠ n in (f : Filter ℕ), complexity (P n) ≤ k) :
    ∃ Q : SpecialGP, complexity Q ≤ k ∧ ∀ d : ℕ, Safe Q d →
      Tendsto (fun n => (P n).eval d) (f : Filter ℕ) (𝓝 (Q.eval d)) := by
  induction k using Nat.strong_induction_on generalizing P with
  | h k ih =>
    have hbounds : ∀ᶠ n in (f : Filter ℕ),
        ⌈|lead (P n)|⌉₊ ≤ k ∧ 0 < exponent (P n) ∧ exponent (P n) ≤ k := by
      filter_upwards [h] with n hn
      generalize P n = R at *
      cases R with
      | atom _ _ hw => simp only [complexity, max_le_iff] at hn; exact ⟨hn.1, hw, hn.2⟩
      | nest _ _ hw _ =>
        simp only [complexity, max_le_iff] at hn
        exact ⟨hn.1, hw, Nat.le_trans (Nat.le_add_right _ _) hn.2⟩
    obtain ⟨x, hx, hlim⟩ := limit_coeff f (fun n => lead (P n)) k
      (hbounds.mono fun _ hn => hn.1)
    obtain ⟨w, hw, hwk, hw'⟩ := limit_integer f (fun n => exponent (P n)) k
      (hbounds.mono fun _ hn => hn.2)
    have ht : ∀ᶠ n in (f : Filter ℕ), terminal (P n) ∨ ¬ terminal (P n) :=
      Eventually.of_forall fun _ => Classical.em _
    rcases Ultrafilter.eventually_or.mp ht with he | he
    · refine ⟨.atom x w hw, max_le hx hwk, ?_⟩
      intro d _
      have hlim' := hlim.mul_const ((d : ℝ) ^ w)
      apply hlim'.congr'
      filter_upwards [hw', he] with n hn he'

      generalize P n = R at *
      cases R with
      | atom a j _ => change j = w at hn; subst j; rfl
      | nest => exact False.elim he'
    · have hs : ∀ᶠ n in (f : Filter ℕ), complexity (suffix (P n)) ≤ k - w := by
        filter_upwards [h, hw', he] with n hn hw₁ he'

        generalize P n = R at *
        cases R with
        | atom => exact False.elim (he' trivial)
        | nest a j _ R =>
          simp only [complexity, max_le_iff] at hn
          change j = w at hw₁
          change complexity R ≤ _
          omega
      obtain ⟨Q, hQ, hconv⟩ := ih (k - w) (by omega) (fun n => suffix (P n)) hs
      refine ⟨.nest x w hw Q, max_le hx (by omega), ?_⟩
      intro d hd
      have hround := (hconv d hd.1).eventually (eventually_round hd.2)
      have hlim' := (hlim.mul_const ((d : ℝ) ^ w)).mul_const (round (Q.eval d) : ℝ)
      apply hlim'.congr'
      filter_upwards [hw', he, hround] with n hn he' hr

      generalize P n = R at *
      cases R with
      | atom => exact False.elim (he' trivial)
      | nest a j hpos R =>
        change j = w at hn
        subst j
        change round (R.eval d) = round (Q.eval d) at hr
        rw [← hr]
        rfl

/-- Pointwise finite-dimensional hitting. The chosen frequencies must work
for all eligible families, but the witness time can be as large as needed.
The enlarged cutoff is used solely to express the absence of a time bound. -/
def PointwiseInput : Prop :=
  ∀ (s : Prefix) (k : ℕ), ∃ t : Prefix, s.Extends t ∧
    ∀ m : ℕ, 0 < m → m ≤ k → ∀ P : Fin m → SpecialGP, (∀ i, complexity (P i) ≤ k) →
      ∃ d : ℕ, ({t with cut := d} : Prefix).Good d ∧
        ∀ i, Safe (P i) d ∧ integerDistance ((P i).eval d) < 1 / ((k : ℝ) + 1)

theorem fromPointwise (h : PointwiseInput) : PrefixInput := by
  intro s k
  obtain ⟨t, he, hw⟩ := h s k
  suffices ∃ N : ℕ, ({t with cut := max t.cut N} : Prefix).Hits k by
    obtain ⟨N, hN⟩ := this
    exact ⟨{t with cut := max t.cut N},
      ⟨he.1, he.2.1.trans (le_max_left _ _), he.2.2⟩, hN⟩
  by_contra! hfail
  unfold Prefix.Hits at hfail
  push Not at hfail
  choose m hm hmk P hbound hn using hfail
  let f := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨r, hr, hrk, hr'⟩ := limit_integer f m k
    (Eventually.of_forall fun n => ⟨hm n, hmk n⟩)
  let test (n : ℕ) (i : Fin r) :=
    if hi : i.val < m n then P n ⟨i.val, hi⟩ else SpecialGP.atom 0 1 one_pos
  have htest (i : Fin r) : ∀ᶠ n in (f : Filter ℕ), complexity (test n i) ≤ k := by
    filter_upwards [hr'] with n hn'
    have hlt : i.val < m n := hn'.symm ▸ i.isLt
    simp only [test, dite_eq_left hlt]
    exact hbound _ _
  choose Q hQ hconv using fun i : Fin r => compact_single f k (fun n => test n i) (htest i)
  obtain ⟨d, hd, hdQ⟩ := hw r hr hrk Q hQ
  have hlim : ∀ᶠ n in (f : Filter ℕ), ∀ i : Fin r,
      integerDistance ((test n i).eval d) < 1 / ((k : ℝ) + 1) := by
    apply eventually_all.mpr
    intro i
    let v := (Q i).eval d
    have hh := (hconv i d (hdQ i).1).sub_const (round v : ℝ)
    have hdist := hh.abs.eventually (gt_mem_nhds (show |v - (round v : ℝ)| <
      1 / ((k : ℝ) + 1) from (hdQ i).2))
    exact hdist.mono fun n hdn => lt_of_le_of_lt (round_le _ _) hdn
  have hge : ∀ᶠ n in (f : Filter ℕ), d ≤ n :=
    (eventually_ge_atTop d).filter_mono (Ultrafilter.of_le _)
  obtain ⟨n, hnr, hdn, hgood⟩ := (hr'.and (hge.and hlim)).exists
  obtain ⟨j, hj⟩ := hn n d ⟨hd.1, hdn.trans (le_max_right _ _), hd.2.2⟩
  have hy := hgood ⟨j.val, by rw [← hnr]; exact j.isLt⟩
  simp only [test, dite_eq_left j.isLt, Fin.eta] at hy
  exact (not_lt_of_ge hj) hy

end NilBohr.Alweiss
