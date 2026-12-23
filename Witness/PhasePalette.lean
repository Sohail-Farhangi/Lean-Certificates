module
public import Witness.Ultra
public import Witness.PET
/-! A finite palette for phases modulo one in the ultrapower. -/
@[expose] public section
noncomputable section
namespace Witness
open Filter
theorem real_palette {ε : ℝ} (he : 0 < ε) :
    ∃ (s : Set ℝ), s.Finite ∧ ∃ c : ℝ → s, ∀ x y, c (x+y) = c x → |y - rnd y| < ε := by
  obtain ⟨s,_,hs,cover⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).finite_cover_balls
    (half_pos he)
  have h (x : ℝ) : ∃ a : s, |Int.fract x - a.val| < ε/2 := by
    obtain ⟨a,ha,hx⟩ := Set.mem_iUnion₂.mp (cover (a := Int.fract x)
      ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩)
    exact ⟨⟨a,ha⟩,by simpa [Metric.mem_ball,Real.dist_eq] using hx⟩
  choose c hc using h
  refine ⟨s,hs,c,?_⟩
  intro x y hxy
  have h₁ := hc (x+y)
  rw [hxy] at h₁
  have h₂ := hc x
  refine (round_nearest (⌊x+y⌋ - ⌊x⌋)).trans_lt ?_
  rw [Int.cast_sub]
  obtain ⟨h₃,h₄⟩ := abs_lt.mp h₁
  obtain ⟨h₅,h₆⟩ := abs_lt.mp h₂
  rw [abs_lt]
  constructor <;> linarith [Int.fract_add_floor x, Int.fract_add_floor (x+y)]

theorem far_palette {ε : ℝ} (he : 0 < ε) :
    ∃ (s : Set ℝ), s.Finite ∧ ∃ c : Far ℝ → s, ∀ x y, c (x+y) = c x → CloseZ ε y := by
  obtain ⟨s,hs,c,h⟩ := real_palette he
  let _ := hs.fintype
  obtain ⟨d,hd⟩ := lift_palette c
  refine ⟨s,hs,d,?_⟩
  intro x y
  induction x,y using Germ.inductionOn₂ with
  | h f g =>
    rw [← Germ.coe_add]
    intro e
    refine Germ.liftPred_coe.mpr ?_
    filter_upwards [hd (f+g),hd f] with i h₁ h₂
    exact h (f i) (g i) (h₁.trans (e.trans h₂.symm))

theorem one_phase {L : Type} [AddCommGroup L] {g : Gauge L} {l : ℕ → L}
    (graphs : Graphs g) (hl : Rich g l) {P : Set (MapB (Far ℝ))} (hP : P.Finite)
    (s : Block) (h : ∀ p ∈ P, p ∅ = 0 ∧ ∃ d, Deg s d p)
    (v : L) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∃ E, RightBlock g l s v δ E ∧ ∀ p ∈ P, CloseZ ε (p E) := by
  obtain ⟨A,ha,c,hc⟩ := far_palette he
  let _ := ha.fintype
  have _ : Nonempty A := ⟨c 0⟩
  obtain ⟨E,hE,x,hx⟩ := polynomial_collision graphs hl hP s h v hd c
  exact ⟨E,hE,fun p hp => hc _ _ (hx p hp)⟩
end Witness
