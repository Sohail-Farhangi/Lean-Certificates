module

public import Sharp.Cosine
public import Sharp.Catalogue

/-! # Prime selection and positive local polynomials -/

@[expose] public section

noncomputable section
open Finset Real Filter Topology

namespace Sharp

namespace Moduli
variable {n : ℕ} (m : Moduli n)

def W := ∑ i, weight (m.q i)

theorem finite_Fourier {d r : ℕ} (hr : r ∈ m.D d) :
    (∑ i, weight (m.q i) * (charT r (coord (m.q i) : Torus)).re) = m.W - d := by
  simp_rw [fun i => m.weight_value i (hr.2.2.1 i)]
  rw [sum_sub_distrib, ← sum_filter, sum_const,hr.2.2.2,nsmul_eq_mul,mul_one]
  rfl

theorem exists_choice {a d : ℝ} (ha : 0 < a) (hn : 0 < n) (h : (1+a)*n < 2*d) :
    ∃ m : Moduli n, (1+a)*m.W < d := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hl : 1/2 < (d/(1+a))/n := by
    field_simp
    linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp (weight_limit.eventually_lt_const hl)
  obtain ⟨m,hm⟩ := moduli_large n N
  refine ⟨m,?_⟩
  rw [mul_comm,← lt_div_iff₀ (by positivity)]
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  calc
    m.W < ∑ _ : Fin n, d/(1+a)/n :=
      sum_lt_sum_of_nonempty univ_nonempty (fun i _ => hN (m.q i) (hm i))
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; field_simp

end Moduli


structure LocalData (b : Block) (s : ℝ) where
  m : Moduli b.n
  L : ℕ
  hL : m.Q ≤ L
  coeffs : ℤ → ℝ
  factor : Factor L coeffs
  values : ∀ r ∈ m.D b.d, coeffs r = -alpha s

/-- Lemma 3.1, with the moduli chosen at the same time and no dependence on the scales. -/
theorem local_polynomial (b : Block) {s : ℝ} (hs : 2 < s) (hsp : s < b.p) :
    Nonempty (LocalData b s) := by
  have hp : 0 < s := by linarith
  have hn : (0:ℝ) < b.n := by exact_mod_cast b.dim
  have h : (1+alpha s)*b.n < 2*b.d := by
    rw [b.dist, alpha]
    have := div_lt_div_of_pos_left (by norm_num : (0:ℝ) < 1) hp hsp
    rw [show (2:ℝ) / s = 2 * (1/s) by ring]
    nlinarith
  obtain ⟨m,hm⟩ := Moduli.exists_choice (alpha_pos hs) b.dim h
  obtain ⟨L,hL,c,hc,hv⟩ := build_factor m.Q (m.D b.d) (fun _ h => ⟨h.1,h.2.1.le⟩)
    (fun i => (coord (m.q i) : Torus)) (fun i => weight (m.q i))
    (fun i => (weight_pos (m.big i)).le) (alpha_pos hs) hm (fun _ h => m.finite_Fourier h)
  exact ⟨⟨m,L,hL,c,hc,hv⟩⟩

def localAt (i : ℕ) := Classical.choice (local_polynomial (blockAt i) (tag_big i) (blockAt_spec i).1)

end Sharp
