module

public import PMix.GeometricLaw
public import PMix.Scheme

/-! # Choosing the losses after fixing one dictionary (§6.4)

The schedule can be chosen after the grouped alphabet. Constants in
the window estimates may depend on the schedule. No lower bound on
the exponential decay rate independent of the dictionary is needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory PMix.Tree PMix.SectionMap
open scoped ENNReal
namespace PMix

theorem choose_inflation {ρ : ℝ} (hρ : 0 < ρ) (h : ρ < 1) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ < 1 ∧ Real.exp ξ * ρ < 1 := by
  obtain ⟨ξ,hξ,hξ'⟩ := exists_between (lt_min zero_lt_one (neg_pos.mpr (Real.log_neg hρ h)))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hξ'
  refine ⟨ξ,hξ,h₁,?_⟩
  rw [← Real.exp_log hρ,← Real.exp_add,Real.exp_lt_one_iff]
  linarith

theorem choose_density {ε a B C θ : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (ht : 0 < θ) (hε : (1+C) / a < ε) :
    ∃ γ : ℝ, 0 < γ ∧ γ < θ ∧ ∀ ξ : ℝ, ξ < 1 → (ξ+C+B*γ) / a < ε := by
  have hb := (div_lt_iff₀ ha).mp hε
  obtain ⟨γ,hγ,hγ'⟩ := exists_between (lt_min ht
    (div_pos (sub_pos.mpr hb) (show 0 < B+1 by linarith)))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hγ'
  have h₃ := (lt_div_iff₀ (show 0 < B+1 by linarith)).mp h₂
  exact ⟨γ,hγ,h₁,fun ξ hξ ↦ (div_lt_iff₀ ha).mpr (by linarith)⟩

/-- Windows with an exponentially small conditional cost. The left side
includes the weight of the entire prefix, not a fresh initial law. -/
structure Tests {I : Type*} [Fintype I] (D : Dictionary I) (f : ℕ → Prop) where
  C : ℝ
  ρ : ℝ
  hC : 0 < C
  hρ : 0 < ρ
  decay : ρ < 1
  bad : ℕ → ℕ → List I → Prop
  conditional : ∀ L (w : List I) l, (D.law f (bad L)).future w.length w (l+1) ≤
    Tree.Avoidance.truncated C ρ L l * D.mass f w

variable {n m : ℕ}

structure Family (n m : ℕ) where
  S : Branches (Fin m) (Fin (n+2) → ℝ)
  A : Fin m → Matrix (Fin (n+2)) (Fin (n+2)) ℝ
  δ : ℝ
  H : S.LinearBranches A δ
  hu : 0 < coneVolume (n+2) S.base
  L : BranchLaw S (coneNormal S.base)
  M : ℝ
  a : ℝ
  hM : 0 < M
  ha : 0 < a
  diam : S.Shrinks M a
  initial : Matrix (Fin (n+2)) (Fin (n+2)) ℝ
  inv : IsUnit initial
  col : ∀ j, 0 < ∑ i, initial i j
  norm : ∀ x ∈ S.base, Normalized (project initial x)

namespace Family

def working (F : Family n m) (f : ℕ → Prop) : Prop :=
  ∃ T : Tests F.L.dictionary f, ∀ L : ℕ,
    ∀ ω ∈ (F.L.dictionary.marked f (T.bad L)).survivors,
      AlignmentData (exchange (evenOrder n) (project F.initial (F.S.code ω)))

def verified (F : Family n m) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ ∀ γ : ℝ, 0 < γ → γ < θ →
    ∀ C₀ P R, Schedule.Sparse γ C₀ P R → F.working (Schedule.forced Schedule.dyadic P R)

def loss (F : Family n m) : ℝ := (1 + Real.log (2 * F.L.D)) / F.a

theorem make (F : Family n m) (v : F.verified) {ε : ℝ} (hε : F.loss < ε) :
    ∃ W : Scheme n (Fin m), W.G.b / W.G.a < ε := by
  obtain ⟨θ,hθ,hv⟩ := v
  obtain ⟨γ,hγ,hγ',hb⟩ := choose_density F.ha F.L.cost hθ hε
  obtain ⟨C₀,P,R,hs⟩ := Schedule.exists_sparse_schedule γ hγ
  obtain ⟨T,hT⟩ := hv γ hγ hγ' C₀ P R hs
  obtain ⟨ξ,hξ,hξ',he⟩ := choose_inflation T.hρ T.decay
  obtain ⟨L,hL⟩ := F.L.dictionary.windows_marked _ T.hC T.hρ
    (Real.one_lt_exp_iff.mpr hξ) he T.bad T.conditional
  have hvol : ∀ x : Fin (n+2) → ℝ, ∀ r : ℝ, 0 < r → r < 1 →
      coneNormal F.S.base (Metric.ball x r) ≤
        ENNReal.ofReal (coneNormalCost F.S.base * r ^ ((n:ℝ)+1)) := by
    have hdim : ((n+2 : ℕ) : ℝ) - 1 = n + 1 := by push_cast; ring
    rw [← hdim]
    exact coneNormal_hvol F.hu (by omega)
  let G := F.L.markedCoding hs (T.bad L) hξ.le F.H.compact F.hM F.ha F.diam
    (coneNormalCost_pos F.hu) zero_lt_one hvol
  exact ⟨⟨_,_,hL,G,F.initial,F.inv,F.col,fun ω _ ↦ F.H.simple (F.S.code_mem_base ω),
    fun ω _ ↦ F.norm _ (F.S.code_mem_base ω),hT L⟩, hb ξ hξ'⟩

end Family

/-- Uniform distortion, arbitrarily many grouped returns and positive
contraction per elementary return suffice. The tests are allowed to depend
on the chosen grouping. No common schedule or decay exponent is needed. -/
def FamiliesAtScale : Prop :=
  ∀ n : ℕ, 2 ≤ n → Even n → ∃ C a : ℝ, 0 < a ∧ ∀ N : ℕ,
    ∃ m : ℕ, ∃ F : Family n m,
      Real.log (2 * F.L.D) ≤ C ∧ a * N ≤ F.a ∧ F.verified

theorem schemes_of_families (H : FamiliesAtScale) : SmallLossSchemes := by
  intro n hn he ε hε
  obtain ⟨C,a,ha,hF⟩ := H n hn he
  obtain ⟨N,hN⟩ := exists_nat_gt ((1+C) / (ε*a))
  obtain ⟨m,F,hC,hscale,hv⟩ := hF N
  refine ⟨m, F.make hv ((div_lt_iff₀ F.ha).mpr ?_)⟩
  have hu := mul_le_mul_of_nonneg_left hscale hε.le
  have hl := (div_lt_iff₀ (mul_pos hε ha)).mp hN
  linarith

theorem theoremA_of_scales (H : FamiliesAtScale) : TheoremA :=
  theoremA_of_schemes (schemes_of_families H)

end PMix
