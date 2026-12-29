/-
Portions adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood,
revision 0364b3e06d1c3b91010358658966a9ae79491f15, Apache-2.0.
Adapted to carry integer labels through the approximation and sampling.
-/
module

public import OAI.Analysis.Littlewood.ModeSampling
public import RankOne.Round
public import RankOne.Labels

/-!
# A sampling bound uniform in the offset variable

Each frequency pair contributes to just one label. On evaluation, its
two terms acquire the same factor z raised to that label. The proof of
mode_uniform allows the coefficients to change as long as their
absolute values stay fixed. This gives one estimate for every z.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open OAI.AsymptoticallyMinimalLittlewood
open scoped BigOperators Topology ContDiff ComplexConjugate
open MeasureTheory Filter Complex QuadraticTail UnitAddTorus Packing Cutoff Sampling

universe uP

theorem mode_uniform {P : Type uP} [Fintype P] (g : P → ℝ → ℂ) (c₀ : P → ℂ)
    (lam b d : P → ℝ) (hgc : ∀ i, HasCompactSupport (g i))
    (hgs : ∀ i, ContDiff ℝ ∞ (g i)) (hgi : ∀ i, tsupport (g i)⊆Set.Ioo (0:ℝ) 1)
    (hgb : ∀ i x, ‖g i x‖≤1) (hlam : ∀ i, lam i≠0)
    {K : ℝ} (hK : 0≤K) (hc : ∀ i, ‖c₀ i‖/Real.sqrt |lam i|≤K)
    (hsparse : ∀ t : ℝ, ∀ i j : P, ∀ l m : ℤ,
      g i (((l : ℝ)-(b i+t))/lam i)≠0 → g j (((m : ℝ)-(b j+t))/lam j)≠0 →
      i=j ∧ l=m) :
    ∃ C : ℝ, 0≤C ∧ ∀ c : P → ℂ, (∀ i, ‖c i‖ = ‖c₀ i‖) → ∀ N : ℕ, 1≤N → ∀ t∈Set.Icc (0:ℝ) 1,
      ‖(1/(Real.sqrt N : ℂ))*∑ k : Fin N,
        modeSum g c lam b d N k*realPhase (2*Real.pi*t*k)‖≤K+C/N := by
  classical
  have hh (i : P) := uniform_poisson_chirp (hgc i) (hgs i)
    (A := 1) (B := |b i|+1) (by norm_num) (by positivity)
    (fun x hx ↦ by have := hgi i hx; constructor <;> linarith [this.1,this.2]) (hlam i)
  choose J C hC hest using hh
  let D := ∑ i, ‖c₀ i‖*C i
  have hD : 0≤D := Finset.sum_nonneg (fun i _ ↦ mul_nonneg (norm_nonneg _) (hC i))
  refine ⟨D,hD,?_⟩
  intro c hcn N hN t ht
  have hNr : (1:ℝ)≤N := by exact_mod_cast hN
  have hN0 : 0<N := by omega
  have hb (i : P) : |b i+t|≤|b i|+1 :=
    (abs_add_le _ _).trans (add_le_add_right (show |t|≤1 by rw [abs_of_nonneg ht.1]; exact ht.2) _)
  let W (i : P) (l : ℤ) := (c i*realPhase (2*Real.pi*N*d i))*stationaryWave (g i) N (lam i) (b i+t) l
  let S : Finset (P × ℤ) := Finset.univ.sigma J |>.map
    ⟨fun p ↦ (p.1,p.2),by intro x y h; exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))⟩
  have hlead : ‖∑ i, ∑ l∈J i, W i l‖≤K := by
    have he : (∑ i, ∑ l∈J i, W i l)=∑ p∈S, W p.1 p.2 := by
      simp only [S,Finset.sum_map,Finset.sum_sigma]
      rfl
    rw [he]
    apply norm_sum_sparse S (fun p ↦ W p.1 p.2) hK
    · intro p _
      simp only [W,norm_mul,norm_realPhase,mul_one,stationaryWave_norm]
      calc
        _ ≤ ‖c p.1‖*(1/Real.sqrt |lam p.1|) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hgb _ _) (Real.sqrt_nonneg _)) (norm_nonneg _)
        _ ≤ K := by simpa only [mul_one_div] using (show ‖c p.1‖/Real.sqrt |lam p.1|≤K by rw [hcn]; exact hc p.1)
    · intro p _ q _ hp hq
      have hgp : g p.1 (((p.2 : ℝ)-(b p.1+t))/lam p.1)≠0 := by
        intro hz; apply hp; simp [W,stationaryWave,hz]
      have hgq : g q.1 (((q.2 : ℝ)-(b q.1+t))/lam q.1)≠0 := by
        intro hz; apply hq; simp [W,stationaryWave,hz]
      exact Prod.ext (hsparse t _ _ _ _ hgp hgq).1 (hsparse t _ _ _ _ hgp hgq).2
  let A (i : P) := (1/(Real.sqrt N : ℂ))*∑ k : Fin N,
    g i ((k : ℝ)/N)*phase (lam i/N) (-(b i+t)) k
  have hA (i : P) : ‖A i-∑ l∈J i, stationaryWave (g i) N (lam i) (b i+t) l‖≤C i/N := by
    have h := (hest i (N : ℝ) (b i+t) hNr (hb i)).2
    rw [tsum_eq_sum_fin _ (fun k hk ↦ by rw [sampled_support_zero (hgi i) hN0 hk,zero_mul])] at h
    simpa only [Int.cast_natCast] using h
  have herr : ‖(∑ i, (c i*realPhase (2*Real.pi*N*d i))*A i)-
      ∑ i, ∑ l∈J i, W i l‖≤D/N := by
    simp only [W,← Finset.mul_sum,← Finset.sum_sub_distrib,← mul_sub]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i, ‖c i‖*(C i/N) := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [norm_mul,norm_realPhase,mul_one] using
          mul_le_mul_of_nonneg_left (hA i) (norm_nonneg (c i))
      _ = D/N := by simp only [D,hcn,Finset.sum_div,mul_div_assoc]
  have he : (1/(Real.sqrt N : ℂ))*∑ k : Fin N,
      modeSum g c lam b d N k*realPhase (2*Real.pi*t*k)=
      ∑ i, (c i*realPhase (2*Real.pi*N*d i))*A i := by
    rw [mode_modulate,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [A]
    ring
  rw [he]
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add herr hlead).trans_eq (add_comm _ _))

variable {M : ℕ} {p δ : ℝ}

lemma Fits.shrink {u : ℕ → ℂ} (h : Fits M p δ u) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Fits M p δ (fun l ↦ (a : ℂ) * u l) := by
  obtain ⟨R,t,hr,ht,ht',he⟩ := h
  refine ⟨R,a*t,hr,mul_nonneg ha ht,(mul_le_of_le_one_left ht ha').trans ht',?_⟩
  apply le_trans _ he
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc,Complex.ofReal_mul,← mul_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  exact mul_le_of_le_one_left (norm_nonneg _) ha'

lemma fits_sum {H : ℕ} (hH : 1 ≤ H) (χ : Fin H → ℝ) (F : Fin H → ℕ → ℂ)
    (hχ : ∀ h, 0≤χ h ∧ χ h≤1) (hF : ∀ h, Fits M p δ (F h))
    (hdisj : ∀ i j, i≠j → χ i*χ j=0) :
    Fits M p δ (fun l ↦ ∑ h, (χ h : ℂ)*F h l) := by
  classical
  obtain ⟨h,hh⟩ : ∃ h, ∀ i, i ≠ h → χ i = 0 := by
    by_cases hn : ∃ h, χ h≠0
    · obtain ⟨h,hh⟩ := hn
      exact ⟨h,fun i hi ↦ (mul_eq_zero.mp (hdisj i h hi)).resolve_right hh⟩
    · push Not at hn
      exact ⟨⟨0,hH⟩,fun i _ ↦ hn i⟩
  have he (l) : (∑ h, (χ h : ℂ)*F h l) = (χ h : ℂ) * F h l :=
    Finset.sum_eq_single h (fun i _ hi ↦ by simp [hh i hi]) (by simp)
  simp_rw [he]
  exact (hF h).shrink (hχ h).1 (hχ h).2

variable {P : Type} [Fintype P]

omit [Fintype P] in
lemma select_energy (a : P → ℕ) (ha : ∀ i, a i < M) (c : P → ℂ) (i : P) :
    ∑ l ∈ Finset.range M, ‖select a c l i‖^2 = ‖c i‖^2 := by
  rw [Finset.sum_eq_single (a i)]
  · simp [select]
  · intro j _ hj; simp [select,Ne.symm hj]
  · simp [ha i]

lemma labels_energy (a : P → ℕ) (ha : ∀ i, a i < M) (g : P → ℝ → ℂ) (c : P → ℂ)
    (lam b d : P → ℝ) (hgc : ∀ i, HasCompactSupport (g i))
    (hgs : ∀ i, ContDiff ℝ ∞ (g i)) (hgi : ∀ i, tsupport (g i)⊆Set.Ioo (0:ℝ) 1)
    (hgb : ∀ i x, ‖g i x‖≤1)
    (hfreq : ∀ i j, i≠j → (lam i≠lam j ∨ ∀ l : ℤ, (l : ℝ)≠b i-b j) ∨
      ∀ x, g i x*conj (g j x)=0) :
    Tendsto (fun N : ℕ ↦ (∑ k : Fin N,
      energy M (fun l ↦ modeSum g (select a c l) lam b d N k))/(N : ℝ))
      atTop (𝓝 (∑ i, ‖c i‖^2*(∫ x : ℝ, ‖g i x‖^2))) := by
  have h := tendsto_finsetSum (Finset.range M) fun l _ ↦
    mode_energy g (select a c l) lam b d hgc hgs hgi hgb hfreq
  have he : (∑ l ∈ Finset.range M, ∑ i, ‖select a c l i‖^2*(∫ x : ℝ, ‖g i x‖^2)) =
      ∑ i, ‖c i‖^2*(∫ x : ℝ, ‖g i x‖^2) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,select_energy a ha]
  rw [he] at h
  apply h.congr'
  filter_upwards [] with N
  simp only [energy, ← Finset.sum_div]
  rw [Finset.sum_comm]

lemma mode_poly (a : P → ℕ) (ha : ∀ i, a i < M) (g : P → ℝ → ℂ) (c : P → ℂ)
    (lam b d : P → ℝ) (N : ℕ) (k : Fin N) (z : ℂ) :
    poly M (fun l ↦ modeSum g (select a c l) lam b d N k) z =
      modeSum g (fun i ↦ c i*z^(a i)) lam b d N k := by
  classical
  simp only [poly,modeSum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (a i)]
  · simp only [select,ite_true]
    ring
  · intro l _ hl
    simp [select,Ne.symm hl]
  · simp [ha i]

end RankOne
