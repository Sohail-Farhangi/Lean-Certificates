module

public import PMix.BlockFault
public import PMix.Flare
public import PMix.EventCost
public import PMix.ClockTransfer
public import PMix.EscapePhase

/-! # Uniform obstruction to rigidity on moving blocks -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade PMix.Cuts
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


theorem flare_cover {τ : ℝ} (ht : 0 < τ) (N : ℕ) :
    {t | fault (height A h ω) τ t N} ⊆ ⋃ I ∈ univ, flare (P.clock N I) τ := by
  intro t he
  by_contra hh
  apply away_of_small_phase ht he
  intro I
  change dist (Tower.phase (t * height A h ω N I)) 1 < τ
  rw [← P.clock_eq]
  exact lt_of_not_ge fun hi ↦ hh (Set.mem_iUnion₂.mpr ⟨I,mem_univ _,hi⟩)

theorem cost_sum {τ : ℝ} (ht : 0 < τ) (N : ℕ) {E : Set ℝ} (he : MeasurableSet E) :
    τ^2 * (law (rep (evenOrder n) P.norm) (event E)).real
      {t | fault (height A h ω) τ t N} ≤
    ∑ J, μ.real (failAt (exchange (evenOrder n) x) (flag E) (P.clock N J)) := by
  have hh := P.flare_cover ht N
  refine (mul_le_mul_of_nonneg_left ((measureReal_mono hh (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)) (sq_nonneg τ)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun J _ ↦ ?_
  rw [← fail_cost (evenOrder n) P.norm he]
  exact flare_bound _ _ _ ht

theorem block_name (hl : l ≤ P.clock p I) :
    (P.level p).Names (flag (P.blockSet p I l)) := by
  intro J u hu y hy z hz
  have hm : ∀ b ∈ (P.level p).floorSet J u,
      b ∈ P.blockSet p I l ↔ J = I ∧ u < l := by
    intro b hb
    constructor
    · intro he
      obtain ⟨a,ha,hb'⟩ := Set.mem_iUnion₂.mp he
      have h₀ := (P.level p).path.level_disjoint (even_valid _) (P.level p).cut hu
        ((mem_range.mp ha).trans_le hl)
      have he : (J,u) = (I,a) := by
        by_contra hn
        exact Set.disjoint_left.mp (h₀ hn) hb hb'
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨rfl,mem_range.mp ha⟩
    rintro ⟨rfl,h⟩
    exact Set.mem_iUnion₂.mpr ⟨u,mem_range.mpr h,hb⟩
  simp only [flag,Set.indicator,hm y hy,hm z hz]

end PMix.Reversal.Chain
