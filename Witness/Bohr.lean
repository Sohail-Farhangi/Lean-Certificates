module
public import Witness.OpenReturns
public import Witness.Operator
/-! A linear test forces arbitrarily close returns for any character. -/
@[expose] public section
noncomputable section
namespace Witness

theorem ColorReturns.character {S : Set ℕ} (h : ColorReturns S) {z : ℂ} (hz : ‖z‖ = 1)
    (B : ℕ) {ε : ℝ} (he : 0 < ε) : ∃ n ∈ S, B < n ∧ ‖z^n-1‖ < ε := by
  classical
  have hn : z ≠ 0 := by intro e; simp [e] at hz
  obtain ⟨D,_,hf,hD⟩ := (isCompact_sphere (0 : ℂ) 1).finite_cover_balls (half_pos he)
  have aux (a : ℤ) : ∃ d : D, dist (z ^ a) d.val < ε/2 := by
    have hz' : z ^ a ∈ Metric.sphere (0:ℂ) 1 := by
      simp [norm_zpow,hz]
    obtain ⟨d,hd,hx⟩ := Set.mem_iUnion₂.mp (hD hz')
    exact ⟨⟨d,hd⟩,hx⟩
  choose c hc using aux
  let _ := hf.fintype
  let e := Fintype.equivFin D
  obtain ⟨n,hn',hB,a,ha⟩ := h (k := 1) (fun _ => id) (fun _ => .var) (fun i => e (c i)) B
  have eq : c (a + n) = c a := e.injective (ha 0)
  have ht := hc (a+n)
  rw [eq] at ht
  have hdist := dist_triangle_right (z^(a+n)) (z^a) (c a).val
  have heq : dist (z ^ (a+(n:ℤ))) (z^a) = ‖z^n-1‖ := by
    rw [dist_eq_norm,zpow_add₀ hn,zpow_natCast,← mul_sub_one, norm_mul,norm_zpow,hz,one_zpow,one_mul]
  rw [heq] at hdist
  exact ⟨n,hn',hB,by linarith [hc a]⟩
end Witness
