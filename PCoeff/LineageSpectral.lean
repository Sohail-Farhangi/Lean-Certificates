module

public import PCoeff.LineageWindows
public import PMix.Diffuse
public import PMix.History

/-! # Spectral tests for a general sequence of return matrices -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree Matrix
open scoped Matrix
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {h : Row k} {δ : ℝ}
    {ω : ℕ → ι} {D : Settings A}

open PMix.Tower PMix.Cascade Finset
open scoped Classical

theorem Fit.limits (r : Fit D δ h ω) (a b : ℝ) (ha : 0 < a) :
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

theorem pinched (r : Fit D δ h ω) :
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

theorem separated (r : Fit D δ h ω) {ε : ℝ} (he : 0 < ε) (p : ℕ) :
    Initial (height A h ω) D.η (D.a/16) p {t | |t| ∈ Set.Icc ε (1-ε)} := by
  let H := height A h ω
  obtain ⟨q,hq⟩ := exists_nat_gt (2*p/D.a)
  filter_upwards [r.initial_compact he,eventually_ge_atTop q] with N hn hN
  intro t ht
  have ha : D.a * ↑N < weight (fault H (D.η/2) t) 0 N := by
    have hf := from_hits (H:=H) (fun _ ↦ fault_abs (t:=t) D.rad.le) (Nat.zero_le N)
    rw [Nat.sub_zero] at hf
    exact (hn |t| ht).trans_le hf
  have hb := weight_skip (fault H (D.η/2) t) 0 N p
  rw [zero_add] at hb
  have hc := (div_lt_iff₀ D.frac).mp (hq.trans_le (Nat.cast_le.mpr hN))
  have hd := mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.sub_le N p) : ((N-p:ℕ):ℝ) ≤ N) D.frac.le
  linarith only [ha,hb,hc,hd,mul_nonneg D.frac.le (Nat.cast_nonneg N)]

variable {L N i : ℕ} {t : ℝ}

theorem backward {η : ℝ} (r : Fit D δ h ω) (hi : N-L ≤ i) (hi' : i ≤ N)
    (ht : ¬ fault (height A h ω) (η / D.B^L) t N) :
    ¬ fault (height A h ω) (η) t i := by
  simp only [fault,away,not_forall,not_lt] at ht ⊢
  obtain ⟨z,hz,he⟩ := ht
  let w := Window.segment ω i (N-i)
  let M := multiply A w
  have hu : IsUnit M := (Admissible.words r.rich.adm w).unit
  have hM : Stretch (D.B^(N-i)) M := by
    simpa only [w,M,seg_len] using Stretch.words r.rich.adm D.stretch w
  have hB := D.two
  refine ⟨z ᵥ* M⁻¹,((LatticeAction.words r.lattice w).inverse hu z).mpr hz,?_⟩
  have hs : height A h ω i ᵥ* M = height A h ω N := by
    rw [show height A h ω i ᵥ* M = height A h ω (i+(N-i)) from
      (height_add A h ω i (N-i)).symm,Nat.add_sub_of_le hi']
  refine (hM.lower _).trans ?_
  rw [sub_vecMul,smul_vecMul,redo_vec _ hu,hs]
  have hle : D.B^(N-i) ≤ D.B^L := pow_le_pow_right₀ (by linarith) (by omega)
  apply (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp he

theorem backward_weight (r : Fit D δ h ω)
    (ht : ¬ fault (height A h ω) (D.η/2 / D.B^L) t N) :
    weight (fault (height A h ω) (D.η/2) t) (N-L) N = 0 := by
  unfold weight violations
  rw [filter_eq_empty_iff.mpr (fun i hi ↦ Lineage.backward r (mem_Ico.mp hi).1 (mem_Ico.mp hi).2.le ht),
    Finset.card_empty,Nat.cast_zero]


end PMix.Lineage
