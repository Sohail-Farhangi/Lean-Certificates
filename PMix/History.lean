module

public import PMix.AllWindows

/-! # Passing the tests to every limiting history -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Tree Matrix Filter Topology Real Finset
open scoped Matrix Classical
namespace PMix.Window

variable {k : ℕ} {ι : Type*} {A : ι → Square k} {h : Row k} {δ : ℝ}
    {ω : ℕ → ι} {D : Settings A} {H X : ℕ → Row k}

/-- The future starting at any chosen origin of a two-sided limiting history,
scaled by total height at that origin. No uniqueness of the history is required. -/
def History (H X : ℕ → Row k) : Prop :=
  ∃ p : ℕ → ℕ, Tendsto p atTop atTop ∧
    ∀ j, Tendsto (fun m ↦ (total (H (p m)))⁻¹ • H (p m+j)) atTop (𝓝 (X j))

theorem History.independent (r : Regular D δ h ω)
    (hx : History (height A h ω) X) : Independent (X 0) := by
  obtain ⟨p,hp,hl⟩ := hx
  exact r.limit_independent (MapClusterPt.of_comp hp (hl 0).mapClusterPt)

theorem eventually_hits {p : ℕ → ℕ}
    (hl : ∀ j, Tendsto (fun m ↦ (total (H (p m)))⁻¹ • H (p m+j)) atTop (𝓝 (X j)))
    {η : ℝ} (he : 0 < η) (u : ℝ) (n : ℕ) :
    ∀ᶠ m in atTop, hits H η (u * (total (H (p m)))⁻¹) (p m) n ⊆ hits X (η/2) u 0 n := by
  have ha (j : ℕ) : ∀ᶠ m in atTop,
      away η ((u * (total (H (p m)))⁻¹) • H (p m+j)) → away (η/2) (u • X j) := by
    by_cases hi : away (η/2) (u • X j)
    · exact Eventually.of_forall fun _ _ ↦ hi
    unfold away at hi
    push Not at hi
    obtain ⟨z,hz,ht⟩ := hi
    have hc : Continuous (fun y : Row k ↦ ‖z - u • y‖) := by fun_prop
    have hb : ‖z - u • X j‖ < η := by linarith
    filter_upwards [(hc.continuousAt.tendsto.comp (hl j)).eventually (gt_mem_nhds hb)]
      with m hm
    intro hs
    rw [← smul_smul] at hs
    exact False.elim ((hs z hz).not_ge hm.le)
  filter_upwards [(eventually_all_finset (range n)).mpr (fun j _ ↦ ha j)] with m hm
  intro j hj
  obtain ⟨hj,hh⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hj,by rw [zero_add]; exact hm j hj hh⟩

theorem Regular.limits (r : Regular D δ h ω) (a b : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ X, History (height A h ω) X → ∀ u : ℝ, a ≤ |u| → |u| ≤ b →
      (D.a/2)*n < ((hits X (D.η/2) u 0 n).card:ℝ) := by
  obtain ⟨d,hd⟩ := r.windows a b ha
  filter_upwards [hd] with n hn
  intro X hx u hu hv
  obtain ⟨p,hp,ht⟩ := hx
  obtain ⟨m,hm,hg⟩ := ((eventually_hits ht D.rad u n).and
    (hp.eventually (eventually_ge_atTop d))).exists
  let y := height A h ω (p m)
  have hy : 0 < total y := (r.at_height (p m)).pos
  have he : scale (height A h ω) (u * (total y)⁻¹) (p m) = |u| := by
    change |u * (total y)⁻¹| * total y = |u|
    rw [abs_mul,abs_inv,abs_of_pos hy,mul_assoc,inv_mul_cancel₀ hy.ne',mul_one]
  exact (hn _ hg _ (hu.trans_eq he.symm) (he.le.trans hv)).trans_le
    (Nat.cast_le.mpr (card_le_card hm))

end PMix.Window
