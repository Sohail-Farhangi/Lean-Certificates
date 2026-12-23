module
public import Witness.Code
public import Witness.Wave
/-! A large common set for all shifts in one tile, also controlling
the doubled transfer modulo one. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

theorem digit_half (b : ZMod 2) : wrap (bitHeight (b+1) - bitHeight b) = half := by
  rw [map_sub]
  rcases (show ∀ j : ZMod 2, j = 0 ∨ j = 1 by decide) b with rfl|rfl
  · simp [bitHeight,half]
  · have ht : -half = half := neg_eq_iff_add_eq_zero.mpr half_twice
    rw [show (1 : ZMod 2)+1 = 0 by decide]
    simpa [bitHeight,half] using ht

theorem digit_double (b : ZMod 2) : 2 • wrap (bitHeight b) = 0 := by
  rw [two_smul]
  by_cases h : b = 0
  · simp [bitHeight,h]
  · simpa [bitHeight,h,half] using half_twice

structure Encoded (T : Tile) (e δ : ℝ) where
  w : Wave
  radius : ℝ
  pos : 0 < radius
  doubles : ∀ x ∈ safe T e, ‖(2:ℕ) • wrap (w.p x)‖ < 2*δ
  shifts : ∀ x ∈ safe T e, ∀ d ∈ T.moves, ∀ u : C1, dist u (d • tick T.len) < radius →
    ‖wrap (w.p (x+u) - w.p x) - half‖ < 3*δ

theorem encode (T : Tile) {e δ : ℝ} (he : 0 < e) (hd : 0 < δ) :
    Nonempty (Encoded T e δ) := by
  obtain ⟨g,hg⟩ := interpolate T he
  obtain ⟨w,hw⟩ := approximate_wave g hd
  obtain ⟨r,hr,ht⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous w.p.continuous) δ hd
  refine ⟨⟨w,r,hr,?_,?_⟩⟩
  · intro x hx
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    have hc := hg i (Finset.mem_range.mp (T.inside hi)) x hx
    have h0 : (2 : ℕ) • wrap (g x) = 0 := by rw [hc,digit_double]
    rw [← sub_zero ((2:ℕ) • _),← h0,← smul_sub,← map_sub]
    apply norm_nsmul_le.trans_lt
    rw [Nat.cast_ofNat]
    exact mul_lt_mul_of_pos_left ((wrap_le _).trans_lt (hw x)) (by norm_num)
  · intro x hx d hh u hu
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    let y := x + d • tick T.len
    have hc : wrap (g y - g x) = half := by
      obtain ⟨h₁,h₂⟩ := T.flip _ hi _ hh
      rw [hg _ h₁ y (on_arc hx d),hg i (Finset.mem_range.mp (T.inside hi)) x hx,h₂,digit_half]
    have hb : |w.p (x+u) - w.p y| < δ := by
      rw [← Real.dist_eq]
      exact ht (by rwa [show y = x + d • tick T.len from rfl,dist_add_left])
    rw [← hc,← map_sub]
    apply (wrap_le _).trans_lt
    rw [abs_lt]
    constructor <;> linarith [(abs_lt.mp (hw y)).1,(abs_lt.mp (hw y)).2,
        (abs_lt.mp (hw x)).1,(abs_lt.mp (hw x)).2,(abs_lt.mp hb).1,(abs_lt.mp hb).2]
end Witness.Torus
