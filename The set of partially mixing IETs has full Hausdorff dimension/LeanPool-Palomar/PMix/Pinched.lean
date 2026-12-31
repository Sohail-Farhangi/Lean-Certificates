module

public import PMix.Thin

/-! # A thin difference set contracts exponentially inside each cell -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Tower Filter
open scoped Classical
namespace PMix.Cascade

variable {k : ℕ} {H : ℕ → Row k} {η ρ β : ℝ}

/-- If two frequencies have few faults, a short initial spacing
forces a short spacing at the midpoint. -/
def Pinched (H : ℕ → Row k) (η ρ β : ℝ) :=
    ∀ᶠ m : ℕ in atTop, ∀ N ≥ m, ∀ z z' : ℝ,
      Thin H η ρ N m z → Thin H η ρ N m z' →
      scale H (z-z') (N-m) < β → scale H (z-z') (N-m/2) < β

variable {ι : Type*} {A : ι → Square k} {h : Row k} {δ : ℝ}
    {ω : ℕ → ι} {D : Settings A}

theorem pinched (r : Regular D δ h ω) :
    Pinched (height A h ω) D.η (D.a/16) (1/(2*D.B)) := by
  let H := height A h ω
  obtain ⟨q,hq⟩ := eventually_atTop.1 r.bands
  filter_upwards [eventually_ge_atTop (2*q+4)] with m hm
  intro N hn z u hz hu hi
  by_contra! hh
  obtain ⟨i,hl,hr,he⟩ := r.band_exists hi hh (by omega)
  have hlen : q ≤ N-i := by omega
  have hlo : D.a * ↑(N-i) < weight (fault H D.η (z-u)) (N-m) N :=
    (hq _ hlen i _ he).trans_le
      ((from_hits (H:=H) (fun _ he ↦ he) (show i ≤ N by omega)).trans (weight_shrink _ hl))
  have hdiff := sub_weight H D.η z u (N-m) N
  have hc : (m:ℝ) ≤ 3 * ↑(N-i) := by
    exact_mod_cast (show m ≤ 3 * (N-i) by omega)
  change weight (fault H (D.η/2) z) (N-m) N ≤ _ at hz
  change weight (fault H (D.η/2) u) (N-m) N ≤ _ at hu
  linarith only [hlo,hdiff,hz,hu,mul_le_mul_of_nonneg_left hc D.frac.le,
    mul_nonneg D.frac.le (Nat.cast_nonneg m)]

end PMix.Cascade
