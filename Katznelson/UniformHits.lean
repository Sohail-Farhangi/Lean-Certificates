module
public import NilBohr.AlweissCompact

@[expose] public section
noncomputable section
namespace NilBohr.Alweiss
open Filter Topology

def HitsAt (S : Set ℕ) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ k → ∀ P : Fin m → SpecialGP, (∀ i, complexity (P i) ≤ k) →
    ∃ d ∈ S, ∀ i, integerDistance ((P i).eval d) < ε

theorem hits_bounded {S : Set ℕ} {k : ℕ} {ε : ℝ}
    (hw : ∀ m : ℕ, 0 < m → m ≤ k → ∀ P : Fin m → SpecialGP, (∀ i, complexity (P i) ≤ k) →
      ∃ d ∈ S, ∀ i, Safe (P i) d ∧ integerDistance ((P i).eval d) < ε) :
    ∃ N : ℕ, HitsAt {d | d ∈ S ∧ d ≤ N} k ε := by
  by_contra hfail
  simp only [HitsAt,Set.mem_ofPred_eq] at hfail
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
      integerDistance ((test n i).eval d) < ε := by
    apply eventually_all.mpr
    intro i
    let v := (Q i).eval d
    have hh := (hconv i d (hdQ i).1).sub_const (round v : ℝ)
    have hdist := hh.abs.eventually (gt_mem_nhds (show |v - (round v : ℝ)| <
      ε from (hdQ i).2))
    exact hdist.mono fun n hdn => lt_of_le_of_lt (round_le _ _) hdn
  have hge : ∀ᶠ n in (f : Filter ℕ), d ≤ n :=
    (eventually_ge_atTop d).filter_mono (Ultrafilter.of_le _)
  obtain ⟨n, hnr, hdn, hgood⟩ := (hr'.and (hge.and hlim)).exists
  obtain ⟨j, hj⟩ := hn n d ⟨hd,hdn⟩
  have hy := hgood ⟨j.val, by rw [← hnr]; exact j.isLt⟩
  simp only [test, dite_eq_left j.isLt, Fin.eta] at hy
  exact (not_lt_of_ge hj) hy

end NilBohr.Alweiss
end
