module
public import Katznelson.Wave

/-! A second period, for the slowly changing right multiplier. -/
@[expose] public section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin

variable {m N : ℕ} {δ α : ℝ}

def phase (m N : ℕ) (x : ℤ) := x • root (m*N)

theorem phase_grid (hm : 0 < m) (hN : 0 < N) (x : ℤ) (l : ℕ) :
    phase m N (x+(l:ℤ)*N) = phase m N x + l • root m := by
  rw [phase,phase,add_smul,mul_smul,natCast_zsmul,natCast_zsmul,Sphere.root_link hm hN]

theorem phase_near (hm : 0 < m) (hN : 0 < N) {t : ℤ} (ht : |(t:ℝ)| ≤ N) :
    ‖phase m N t‖ ≤ 1/(m:ℝ) := by
  rw [phase,root,← AddCircle.coe_zsmul,zsmul_eq_mul,mul_one_div]
  apply (torus_bound _).trans
  rw [abs_div,Nat.cast_mul,abs_of_pos (by positivity : (0:ℝ) < m*N)]
  field_simp
  exact ht

structure Tempo (N : ℕ) (δ α : ℝ) where
  m : ℕ
  long : 2 ≤ m
  h : ℤ → Spin
  per : Function.Periodic h ((m*N:ℕ):ℤ)
  slow : ∀ x t : ℤ, |(t:ℝ)| ≤ N → dist (h (x+t)) (h x) < δ
  sample : ∀ x : ℤ, Spacer.Coupled Spacer.law
    (fun l : Fin m => h (x+(l.val:ℤ)*N)) δ α

theorem tempo (hN : 0 < N) (hδ : 0 < δ) (ha : 0 < α) : Nonempty (Tempo N δ α) := by
  obtain ⟨m,r,hm,_,hs,hc⟩ := Spacer.spacer hδ ha
  refine ⟨⟨m,hm,r ∘ phase m N,?_,?_,?_⟩⟩
  · intro x
    simp only [Function.comp_apply,phase,add_smul,natCast_zsmul,
      root_order (by positivity : 0 < m*N),add_zero]
  · intro x t ht
    simp only [Function.comp_apply,phase,add_smul]
    exact hs _ _ (phase_near (by omega) hN ht)
  intro x
  simp only [Function.comp_apply,phase_grid (by omega : 0 < m) hN]
  exact hc _

end Katznelson.Tower
end
