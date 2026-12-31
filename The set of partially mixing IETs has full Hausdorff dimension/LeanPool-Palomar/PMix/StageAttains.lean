module

public import PMix.StageBound

/-! # Attainable positive near-return mass at bounded stage growth -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix
namespace PMix.Reversal

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A}

theorem scales_top (r : Regular D δ h ω) :
    Tendsto (fun m ↦ total (height A h ω m)) atTop atTop := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const
    r.dir.pos
  apply tendsto_atTop_mono _ ht
  intro m
  have hh := height_growth r.rich r.dir (word ω m)
  rw [length_word] at hh
  exact hh

theorem stage_attains (r : Regular D δ h ω) (hx : Normalized x) (hs : 0 < σ)
    (W : ∀ b, Stage x (height A h ω b) σ) :
    ∃ c : ℝ, 0 < c ∧ AttainsNear (exchange (evenOrder n) x) c := by
  have hδ := r.rich.pos
  have hb := D.two
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (1/(σ*δ)) (by norm_num : (1:ℝ) < 2)
  refine ⟨δ * σ / (D.B ^ d),by positivity,?_⟩
  intro b hb' e he N
  let H := height A h ω
  have ht : Tendsto (fun m ↦ δ * total (H m)) atTop atTop :=
    (scales_top r).const_mul_atTop hδ
  obtain ⟨m,hm,hN⟩ := ((ht.eventually (eventually_ge_atTop (1/e))).and
    (ht.eventually (eventually_ge_atTop (N:ℝ)))).exists
  let U := W m
  let V := W (m+d)
  have hm' := r.at_height m
  have hn' := r.at_height (m+d)
  have hlow : total (H m) ≤ σ * (δ * total (H (m+d))) := by
    have hn := height_growth r.rich hm' (Window.segment ω m d)
    rw [seg_len,← height_add] at hn
    have hu := mul_le_mul_of_nonneg_right
      ((div_lt_iff₀ (mul_pos hs hδ)).mp hd).le hm'.pos.le
    rw [← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left hn (mul_pos hs hδ).le)
    linarith only [hu]
  have hh : total U.width ≤ e := by
    have hv := (div_le_iff₀ he).mp hm
    exact le_of_mul_le_mul_left ((U.le_area hx hm').trans hv) (mul_pos hδ hm'.pos)
  have hu : total (H (m+d)) ≤ D.B ^ d * total (H m) := by
    have ht' := (Stretch.words r.rich.adm D.stretch (Window.segment ω m d)).grows _ hm'.nonneg
    rwa [seg_len,← height_add] at ht'
  have hfit := U.fits V hx hm' hn' hs hlow
  refine ⟨(itinerary V.word 0).length,?_,hb'.trans_le
    (U.stage_return V hx hm' hn' hδ hs (by positivity) hlow hu hh 0)⟩
  apply le_trans _ (U.path.nested (even_valid _) U.cut V.path V.cut hfit 0)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [U.length]
  exact hN.trans (hm'.spread 0)

end PMix.Reversal
