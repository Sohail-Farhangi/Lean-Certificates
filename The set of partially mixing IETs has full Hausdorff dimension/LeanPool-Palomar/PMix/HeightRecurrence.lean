module

public import PMix.Chain

/-! # Simultaneous recurrence along every choice of tower heights -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Tree Matrix Filter Topology MeasureTheory
open scoped Matrix
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)

theorem overlap :
    ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ (b : ℕ) (j : Fin (n+2)),
      Nonempty (Tiles (nearSet (exchange (evenOrder n) x) (P.clock (b+1+d) j) (P.mesh (b+1)))
        c (P.mesh b)) := by
  have hδ := P.regular.rich.pos
  have hs := P.positive
  have hb := D.two
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (1/(σ*δ)) (by norm_num : (1:ℝ) < 2)
  refine ⟨d,δ*σ / (D.B^(1+d)),by positivity,?_⟩
  intro b j
  have hd₁ := P.regular.at_height b
  have hd₂ := P.regular.at_height (b+1)
  have hd₃ := P.regular.at_height (b+1+d)
  refine ⟨(P.level b).near_tiles (P.level (b+1)) (P.level (b+1+d)) P.norm
    hd₁ hd₂ hd₃ hδ hs (by positivity) ?_ ?_ (P.refine_next b) j⟩
  · have ht := (Stretch.words P.regular.rich.adm D.stretch
      (Window.segment ω b (1+d))).grows _ hd₁.nonneg
    rwa [seg_len,← height_add,← Nat.add_assoc] at ht
  · have hn := height_growth P.regular.rich hd₂ (Window.segment ω (b+1) d)
    rw [seg_len,← height_add] at hn
    have hu := mul_le_mul_of_nonneg_right
      ((div_lt_iff₀ (mul_pos hs hδ)).mp hd).le hd₂.pos.le
    rw [← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left hn (mul_pos hs hδ).le)
    linarith only [hu]

theorem all_returns : ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ → Fin (n+2),
    UniformReturn (exchange (evenOrder n) x) (fun b ↦ P.clock b (j b)) c := by
  obtain ⟨d,c,hc,ht⟩ := P.overlap
  have hd : Tendsto (fun b : ℕ ↦ b+1) atTop atTop :=
    tendsto_atTop_mono (fun b ↦ Nat.le_succ b) tendsto_id
  refine ⟨c,hc,?_⟩
  intro j S hs
  rw [← liminf_nat_add (fun b ↦ corr (exchange (evenOrder n) x) S S
    (P.clock b (j b))) (1+d)]
  have hh := return_of_tiles (q := fun b ↦ P.clock (b+1+d) (j (b+1+d)))
    (exchange_preserves _ P.norm) hc P.mesh_zero (P.mesh_zero.comp hd)
    (fun b ↦ ht b (j (b+1+d))) S hs
  simpa only [Nat.add_assoc] using hh

end PMix.Reversal.Chain
namespace PMix.Reversal
open PMix.Window
variable {n : ℕ} {x : Row (n+2)}

theorem regular_pr (hx : x ∈ regularParameters n) :
    ∃ c : ℝ, 0 < c ∧ PR (exchange (evenOrder n) x) c := by
  obtain ⟨_,_,_,_,_,_,_,⟨P⟩⟩ := chain_exists hx
  obtain ⟨c,hc,hr⟩ := P.all_returns
  exact ⟨c,hc,_,P.clock_top (fun _ ↦ 0),hr _⟩

end PMix.Reversal
