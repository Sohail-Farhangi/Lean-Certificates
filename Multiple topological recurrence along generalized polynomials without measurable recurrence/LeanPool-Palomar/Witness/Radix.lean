module
public import Witness.Cube

@[expose] public section
noncomputable section
namespace Witness
open Filter

def base (A N : ℕ) := 2*A + 3*N

theorem large_base {h : ℕ} (N : ℕ) {ε : ℝ} {G : Finset (Word h)}
    (hg : (1-ε)*mass (Cell h) < (G.card : ℝ)) :
    ∃ A : ℕ, 0 < A ∧ (1-ε) * ((base A N : ℝ)^width h) < (G.card : ℝ) * (A:ℝ)^width h := by
  let n := width h
  have hlim : Tendsto (fun A : ℕ => (1-ε)*(2+(3*N:ℝ)/A)^n)
      atTop (nhds ((1-ε)*(2:ℝ)^n)) := by
    simpa using ((tendsto_const_nhds (x := (2:ℝ))).add
        (tendsto_natCast_atTop_atTop.const_div_atTop (3*N : ℝ))).pow n
      |>.const_mul (1-ε)
  have hG : (1-ε)*(2:ℝ)^n < G.card := by simpa [n,mass,Cell,Bit,ZMod.card] using hg
  obtain ⟨A,hA,h⟩ := ((eventually_gt_atTop 0).and
    (hlim.eventually (gt_mem_nhds hG))).exists
  have ha : 0 < (A:ℝ) := by positivity
  refine ⟨A,hA,?_⟩
  have hx := mul_lt_mul_of_pos_right h (pow_pos ha n)
  rw [mul_assoc,← mul_pow,add_mul,div_mul_cancel₀ _ ha.ne'] at hx
  simpa [base,n] using hx
end Witness
