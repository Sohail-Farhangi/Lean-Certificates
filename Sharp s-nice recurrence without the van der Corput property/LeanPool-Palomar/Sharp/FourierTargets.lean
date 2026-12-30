module

public import Sharp.Statements
public import Sharp.Bridges

/-! # Certificate targets for the local polynomial and separated product -/

@[expose] public section

noncomputable section
open Finset MeasureTheory Filter Topology Real

namespace Sharp

open scoped Filter ComplexConjugate ENNReal

namespace Certified

/-- Lemma 3.1. The coefficient and degree assertions are expressed by actual integrals. -/
theorem lemma_3_1 (n d : ℕ) (m : Paper.Primes n) (s : ℝ) (hs : 2 < s)
    (h : Paper.W m < (d:ℝ)/(1+(1-2/s))) :
    ∃ L ≥ Paper.modulus m, ∃ a : ℤ → ℝ, Paper.regular L a ∧ Continuous (Paper.polynomial L a) ∧
      (∀ x, Paper.polynomial L a (-x) = Paper.polynomial L a x) ∧
      Paper.coeff (Paper.polynomial L a) 0 = 1 ∧
      (∀ r ∈ Paper.D m d, Paper.coeff (Paper.polynomial L a) r = -((1-2/s:ℝ):ℂ)) ∧
      ∀ k : ℤ, L < k.natAbs → Paper.coeff (Paper.polynomial L a) k = 0 := by
  obtain ⟨L,hl,a,ha,hc,he,hz,hr,hd⟩ := m.toModuli.local_polynomial (d := d) hs h
  exact ⟨L,hl,a,⟨ha.even,ha.init,ha.pos⟩,hc,he,hz,hr,hd⟩

/-- Lemma 3.2: the full sequence converges, including exact coefficients everywhere. -/
theorem lemma_3_2 (L H : ℕ → ℕ) (a : ℕ → ℤ → ℝ)
    (ha : ∀ j, Paper.regular (L j) (a j))
    (hs : ∀ m, 3 * (∑ j ∈ range m, L j * H j) < H m) :
    ∃ (σ : ℕ → ProbabilityMeasure Paper.Circle) (ν : ProbabilityMeasure Paper.Circle),
      (∀ m, (σ m).toMeasure = Paper.stage L H a m) ∧ Tendsto σ atTop (𝓝 ν) ∧
      ν.toMeasure.map (fun x => -x) = ν.toMeasure ∧
      (∀ k e f, Paper.expansion L H k e → Paper.expansion L H k f → e = f) ∧
      (∀ e : ℕ → ℤ, (∀ j, (e j).natAbs ≤ L j) → ∀ m, (∀ j, m ≤ j → e j = 0) →
        Paper.fourierCoeff ν (∑ j ∈ range m, e j * (H j : ℤ)) =
        ∏ j ∈ range m, Paper.coeff (Paper.polynomial (L j) (a j)) (e j)) ∧
      (∀ k, (¬ ∃ e, Paper.expansion L H k e) → Paper.fourierCoeff ν k = 0) ∧
      ∀ j (k : ℤ), k.natAbs ≤ L j →
        Paper.fourierCoeff ν (H j * k) = Paper.coeff (Paper.polynomial (L j) (a j)) k := by
  have h : ∀ j, Factor (L j) (a j) := fun j => ⟨(ha j).1,(ha j).2.1,(ha j).2.2⟩
  obtain ⟨ν,hν,hsy,hf,he⟩ := riesz_product h (H := H) hs
  refine ⟨rieszStage h hs,ν,fun _ => rfl,hν,hsy,hf.unique,?_,hf.absent,?_⟩
  · intro e hb m hm
    refine (hf.represented e hb m hm).trans ?_
    apply Finset.prod_congr rfl
    intro j _
    exact ((h j).fourier (e j) |>.trans (ite_eq_left (in_band.mpr (hb j)))).symm
  · intro j k hk
    exact (he j k (in_band.mpr hk)).trans
      (((h j).fourier k).trans (ite_eq_left (in_band.mpr hk))).symm

end Certified

end Sharp
