module

public import IET.LocalSurvive

/-!
# Compactness and a uniform positive lower width for minimal layouts
-/

@[expose] public section
noncomputable section

namespace IET.Chart

open Filter MeasureTheory Set
open scoped Topology

variable {T : ℝ → ℝ} {ι : Type} [Fintype ι]
  {K : ℕ → Layout ι} {R : ℕ → ι → ℝ} {m c : ℝ}

/-- Sequential compactness of the realizable family at fixed area
and with a positive uniform lower bound on the rescaled roofs. -/
theorem compact_minimal (hc : 0 < c)
    (h : ∀ n, Minimal T (K n) (R n))
    (hm : ∀ n, ∑ i, (K n).w i * R n i = m)
    (hr : ∀ n i, c ≤ R n i) :
    ∃ (s : ℕ → ℕ) (L : Layout ι) (r : ι → ℝ),
      StrictMono s ∧ Matches (K ∘ s) (R ∘ s) L r id ∧ Minimal T L r ∧
      (∑ i, L.w i * r i = m) ∧ (∀ i, c ≤ r i) := by
  obtain ⟨s,hs,⟨A⟩⟩ := accumulation (fun n => (h n).pos) hm
  have hp := A.survive (fun n => h (s n)) hc (fun n => hr (s n))
  have hw (i : ι) : c ≤ A.roof i := A.roof_ge (fun n => hr (s n)) (hp i)
  refine ⟨s, A.layout hp, A.roof, hs, A.full_matches hp,
    ⟨fun i => hc.trans_le (hw i), (A.full_matches hp).realized (fun n => (h (s n)).realized),
      (h 0).least⟩,?_,hw⟩
  have ht := tendsto_finsetSum Finset.univ fun i _ => (A.tw i).mul (A.roof_limit (hp i))
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (.of_forall fun n => (hm (s n)).symm))

/-- A *single* lower bound for all letters of all charts in the
fixed-area family. Minimality is over all realized positive roofs. -/
theorem uniform_width (T : ℝ → ℝ) (ι : Type) [Fintype ι] (m : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (L : Layout ι) (r : ι → ℝ), Minimal T L r →
      (∑ i, L.w i * r i = m) → (∀ i, c ≤ r i) → ∀ i, δ ≤ L.w i := by
  by_contra! h
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose K R hm ha hr j hj using fun n => h (e n) (by unfold e; positivity)
  obtain ⟨s,L,r,hs,ht,_,_,_⟩ := compact_minimal hc hm ha hr
  have hlt (i : ι) : ∀ᶠ n in atTop, e (s n) < (K (s n)).w i :=
    (he.comp hs.tendsto_atTop).eventually_lt (ht.w i) (L.pos i)
  obtain ⟨n,hn⟩ := (eventually_all.mpr hlt).exists
  exact (hj (s n)).not_ge (hn (j (s n))).le

/-- Boundedness of the roofs follows from the width bound, not as
an extra compactness assumption. -/
theorem uniform_roof (T : ℝ → ℝ) (ι : Type) [Fintype ι] (m : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ M : ℝ, ∀ (L : Layout ι) (r : ι → ℝ), Minimal T L r →
      (∑ i, L.w i * r i = m) → (∀ i, c ≤ r i) → ∀ i, r i ≤ M := by
  obtain ⟨δ,hδ,hw⟩ := uniform_width T ι m hc
  refine ⟨m/δ, fun L r h ha hr i => ?_⟩
  rw [le_div_iff₀ hδ, mul_comm]
  refine (mul_le_mul_of_nonneg_right (hw L r h ha hr i) (h.pos i).le).trans ?_
  exact (Finset.single_le_sum (f := fun j => L.w j * r j)
    (fun j _ => mul_nonneg (L.pos j).le (h.pos j).le) (Finset.mem_univ i)).trans_eq ha

end IET.Chart

end
