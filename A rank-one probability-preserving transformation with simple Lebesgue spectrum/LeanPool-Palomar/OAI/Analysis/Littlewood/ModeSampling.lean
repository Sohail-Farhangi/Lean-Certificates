/-
Adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood, Apache-2.0.
Upstream revision 0364b3e06d1c3b91010358658966a9ae79491f15. Modified for modular Lean 4.36,
with restricted imports, selected lemmas, and changes for compatibility.
-/
module

public import OAI.Analysis.Littlewood.SamplingEnergy

@[expose] public section

set_option maxHeartbeats 1600000

namespace OAI

universe uP

namespace AsymptoticallyMinimalLittlewood.Sampling
noncomputable section
open scoped BigOperators Topology ContDiff ComplexConjugate
open MeasureTheory Filter Complex QuadraticTail

lemma realPhase_mul_conj (x y : ℝ) :
    realPhase x*conj (realPhase y)=realPhase (x-y) := by
  rw [realPhase,realPhase,realPhase,← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_sub]
  ring

lemma realPhase_zero : realPhase 0=1 := by simp [realPhase]

def modeSum {P : Type uP} [Fintype P] (g : P → ℝ → ℂ) (c : P → ℂ)
    (lam b d : P → ℝ) (N : ℕ) (k : Fin N) : ℂ :=
  ∑ i, c i*realPhase (2*Real.pi*N*d i)*g i ((k : ℝ)/N)*phase (lam i/N) (-b i) k

lemma norm_sq_modeSum {P : Type uP} [Fintype P] (g : P → ℝ → ℂ) (c : P → ℂ)
    (lam b d : P → ℝ) (N : ℕ) :
    (((∑ k : Fin N, ‖modeSum g c lam b d N k‖^2)/(N : ℝ) : ℝ) : ℂ)=
      ∑ i, ∑ j, (c i*conj (c j))*realPhase (2*Real.pi*N*(d i-d j))*
        finiteAverage (fun x ↦ g i x*conj (g j x)) N (lam i-lam j) (b i-b j) := by
  classical
  simp only [Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_pow]
  have he (z : ℂ) : (‖z‖ : ℂ)^2=z*conj z := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  simp_rw [he]
  simp only [modeSum,map_sum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin N))]
  simp only [Finset.sum_div,finiteAverage,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simp only [map_mul,Complex.ofReal_natCast]
  have hp := phase_mul_conj (lam i/N) (-b i) (lam j/N) (-b j) (k : ℝ)
  rw [← sub_div,show -b i - -b j= -(b i-b j) by ring] at hp
  have hd := realPhase_mul_conj (2*Real.pi*N*d i) (2*Real.pi*N*d j)
  rw [show 2*Real.pi*N*d i-2*Real.pi*N*d j=2*Real.pi*N*(d i-d j) by ring] at hd
  calc
    _ = (c i*conj (c j))*(realPhase (2*Real.pi*N*d i)*conj (realPhase (2*Real.pi*N*d j)))*
      (g i ((k : ℝ)/N)*conj (g j ((k : ℝ)/N)))*
      (phase (lam i/N) (-b i) k*conj (phase (lam j/N) (-b j) k))/(N : ℂ) := by ring
    _ = _ := by rw [hd,hp]; ring

lemma amplitude_pair_compact {g h : ℝ → ℂ} (hg : HasCompactSupport g) :
    HasCompactSupport (fun x ↦ g x*conj (h x)) := hg.mul_right

lemma amplitude_pair_smooth {g h : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (fun x ↦ g x*conj (h x)) :=
  hg.mul (Complex.conjCLE.contDiff.comp hh)

lemma amplitude_pair_support {g h : ℝ → ℂ} (hg : tsupport g⊆Set.Ioo (0:ℝ) 1) :
    tsupport (fun x ↦ g x*conj (h x))⊆Set.Ioo (0:ℝ) 1 :=
  tsupport_mul_subset_left.trans hg

lemma diagonal_integral (g : ℝ → ℂ) :
    (∫ x : ℝ, g x*conj (g x))=((∫ x : ℝ, ‖g x‖^2 : ℝ) : ℂ) := by
  simp_rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  exact integral_ofReal

/-- Fixed-data mean square sampling, including the equal-curvature case.
Separated blocks may be handled by the zero-product alternative. -/
theorem mode_energy {P : Type uP} [Fintype P] (g : P → ℝ → ℂ) (c : P → ℂ)
    (lam b d : P → ℝ) (hgc : ∀ i, HasCompactSupport (g i))
    (hgs : ∀ i, ContDiff ℝ ∞ (g i)) (hgi : ∀ i, tsupport (g i)⊆Set.Ioo (0:ℝ) 1)
    (hgb : ∀ i x, ‖g i x‖≤1)
    (hfreq : ∀ i j, i≠j → (lam i≠lam j ∨ ∀ l : ℤ, (l : ℝ)≠b i-b j) ∨
      ∀ x, g i x*conj (g j x)=0) :
    Tendsto (fun N : ℕ ↦ (∑ k : Fin N, ‖modeSum g c lam b d N k‖^2)/(N : ℝ))
      atTop (𝓝 (∑ i, ‖c i‖^2*(∫ x : ℝ, ‖g i x‖^2))) := by
  classical
  let V (i j : P) (N : ℕ) : ℂ := (c i*conj (c j))*realPhase (2*Real.pi*N*(d i-d j))*
    finiteAverage (fun x ↦ g i x*conj (g j x)) N (lam i-lam j) (b i-b j)
  have hV (i j : P) : Tendsto (V i j) atTop
      (𝓝 (if i=j then ((‖c i‖^2*(∫ x : ℝ, ‖g i x‖^2) : ℝ) : ℂ) else 0)) := by
    by_cases hij : i=j
    · subst j
      simp only [V,sub_self,mul_zero,realPhase_zero,mul_one]
      have h := (finiteAverage_diagonal (amplitude_pair_compact (hgc i))
        (amplitude_pair_smooth (hgs i) (hgs i)) (amplitude_pair_support (hgi i))).const_mul (c i*conj (c i))
      rw [diagonal_integral] at h
      simpa only [Complex.mul_conj,Complex.normSq_eq_norm_sq,
        Complex.ofReal_mul,ite_true] using h
    · rw [ite_eq_right hij]
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero]
      have ht : Tendsto (fun N : ℕ ↦ ‖finiteAverage (fun x ↦ g i x*conj (g j x)) N
          (lam i-lam j) (b i-b j)‖) atTop (𝓝 0) := by
        rcases hfreq i j hij with hf | hz
        · apply finiteAverage_zero (amplitude_pair_compact (hgc i))
            (amplitude_pair_smooth (hgs i) (hgs j)) (amplitude_pair_support (hgi i))
            (by norm_num : (0:ℝ)≤1) ?_ (hf.imp (sub_ne_zero.mpr) id)
          intro x
          rw [norm_mul,norm_conj]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hgb i x)).trans (hgb j x)
        · simp only [finiteAverage,hz,zero_mul,Finset.sum_const_zero,mul_zero,norm_zero]
          exact tendsto_const_nhds
      have he (N : ℕ) : ‖V i j N‖=‖c i*conj (c j)‖*
          ‖finiteAverage (fun x ↦ g i x*conj (g j x)) N (lam i-lam j) (b i-b j)‖ := by
        simp only [V,norm_mul,norm_realPhase,mul_one]
      simp_rw [he]
      simpa only [mul_zero] using ht.const_mul ‖c i*conj (c j)‖
  have ht := tendsto_finsetSum Finset.univ (fun i _ ↦
    tendsto_finsetSum Finset.univ (fun j _ ↦ hV i j))
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true] at ht
  have ht' := continuous_re.tendsto _ |>.comp ht
  simp only [Complex.re_sum,Complex.ofReal_re] at ht'
  apply ht'.congr'
  filter_upwards [] with N
  have he := norm_sq_modeSum g c lam b d N
  dsimp [V] at *
  rw [← he]
  simp only [Complex.ofReal_re]

end
end AsymptoticallyMinimalLittlewood.Sampling

namespace AsymptoticallyMinimalLittlewood.Sampling
noncomputable section
open scoped BigOperators Topology ContDiff ComplexConjugate
open MeasureTheory Filter Complex QuadraticTail

lemma norm_sum_sparse {P : Type uP} (s : Finset P) (f : P → ℂ) {K : ℝ}
    (hK : 0≤K) (hb : ∀ i∈s, ‖f i‖≤K)
    (hs : ∀ i∈s, ∀ j∈s, f i≠0 → f j≠0 → i=j) : ‖∑ i∈s, f i‖≤K := by
  classical
  by_cases h : ∃ i∈s, f i≠0
  · obtain ⟨i,hi,hfi⟩ := h
    rw [Finset.sum_eq_single i]
    · exact hb i hi
    · intro j hj hji
      by_contra hjf
      exact hji (hs j hj i hi hjf hfi)
    · exact fun hn ↦ (hn hi).elim
  · have hz : ∀ i∈s, f i=0 := by simpa using h
    simpa only [Finset.sum_eq_zero hz,norm_zero] using hK

lemma phase_modulate (lam b t x : ℝ) :
    phase lam (-b) x*realPhase (2*Real.pi*t*x)=phase lam (-(b+t)) x := by
  simp only [phase,realPhase,← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma mode_modulate {P : Type uP} [Fintype P] (g : P → ℝ → ℂ) (c : P → ℂ)
    (lam b d : P → ℝ) (N : ℕ) (t : ℝ) :
    ∑ k : Fin N, modeSum g c lam b d N k*realPhase (2*Real.pi*t*k)=
    ∑ i, (c i*realPhase (2*Real.pi*N*d i))*
      ∑ k : Fin N, g i ((k : ℝ)/N)*phase (lam i/N) (-(b i+t)) k := by
  simp only [modeSum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = (c i*realPhase (2*Real.pi*N*d i))*(g i ((k : ℝ)/N)*
      (phase (lam i/N) (-b i) k*realPhase (2*Real.pi*t*k))) := by ring
    _ = _ := by rw [phase_modulate]

end
end AsymptoticallyMinimalLittlewood.Sampling

end OAI
