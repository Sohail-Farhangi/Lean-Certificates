module

public import PMix.Ambient
public import PMix.Statement
public import PMix.Consequences

/-! # The sharp upper bound and the lower bound that suffices
The permutation and coefficient in each approximation can vary. No argument
about uncountable stability of Hausdorff dimension is used.
-/

@[expose] public section

open Set Filter
open scoped ENNReal

namespace PMix

variable {k : ℕ} {g : Bool} {P Q : Property}

theorem dimension_eq (k : ℕ) (g : Bool) (P : Property) :
    dimension k g P = ⨆ π : Equiv.Perm (Fin k), dimH (lengths π g P) := by
  simp only [dimension, dimH_euclidean]

theorem dimension_le (k : ℕ) (hk : 1 ≤ k) (g : Bool) (P : Property) :
    dimension k g P ≤ ((k - 1 : ℕ) : ℝ≥0∞) := by
  rw [dimension_eq]
  refine iSup_le fun π ↦ le_trans ?_ (dimH_sum_one_le k hk)
  exact dimH_mono fun _ hx ↦ hx.1.2

theorem dimension_mono (k : ℕ) (g : Bool) (h : ∀ T, P T → Q T) :
    dimension k g P ≤ dimension k g Q := by
  rw [dimension_eq, dimension_eq]
  exact iSup_mono fun _ ↦ dimH_mono fun _ hx ↦ ⟨hx.1, hx.2.1, h _ hx.2.2⟩

theorem dimension_genuine_le (k : ℕ) (g : Bool) (P : Property) :
    dimension k true P ≤ dimension k g P := by
  rw [dimension_eq, dimension_eq]
  exact iSup_mono fun _ ↦ dimH_mono fun _ hx ↦ ⟨hx.1, fun _ ↦ hx.2.1 rfl, hx.2.2⟩

theorem simultaneous.hasPM {T : ℝ → ℝ} (h : simultaneous T) : PMix.hasPM T := by
  obtain ⟨a, ha, ha', hp, -⟩ := h
  exact ⟨a, ha, ha', hp⟩

theorem bounds (k : ℕ) (hk : 1 ≤ k) (g : Bool) :
    dimension k true simultaneous ≤ dimension k g simultaneous ∧
    dimension k g simultaneous ≤ dimension k g hasPM ∧
    dimension k g hasPM ≤ ((k - 1 : ℕ) : ℝ≥0∞) :=
  ⟨dimension_genuine_le k g _, dimension_mono k g (fun _ h ↦ h.hasPM),
   dimension_le k hk g _⟩

theorem theoremA_iff :
    TheoremA ↔ ∀ k : ℕ, 4 ≤ k →
      ((k - 1 : ℕ) : ℝ≥0∞) ≤ dimension k true simultaneous := by
  constructor
  · exact fun h k hk ↦ (h k hk true).1.ge
  intro h k hk g
  obtain ⟨h₁,h₂,h₃⟩ := bounds k (by omega) g
  have h₀ := (h k hk).trans h₁
  exact ⟨le_antisymm (h₂.trans h₃) h₀, le_antisymm h₃ (h₀.trans h₂)⟩

/-- Form of the dynamical conclusion with all the quantifiers explicit. -/
def Realizes (π : Equiv.Perm (Fin k)) (x : Fin k → ℝ) : Prop :=
  Normalized x ∧ Genuine π x ∧
  ∃ a : ℝ, 0 < a ∧ a < 1 ∧ PM (exchange π x) a ∧
    ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧ ComplementLimit (exchange π x) a q

theorem Realizes.mem {π : Equiv.Perm (Fin k)} {x : Fin k → ℝ} (h : Realizes π x) :
    x ∈ lengths π true simultaneous := by
  obtain ⟨hn,hg,a,ha,ha',hp,q,hq,hl⟩ := h
  exact ⟨hn, fun _ ↦ hg, a, ha, ha', hp, hl.pr hq ha.le⟩

theorem theoremA_of_families
    (families : ∀ k : ℕ, 4 ≤ k → ∀ s : ℝ≥0∞, s < ((k - 1 : ℕ) : ℝ≥0∞) →
      ∃ (π : Equiv.Perm (Fin k)) (F : Set (Fin k → ℝ)), s ≤ dimH F ∧
        ∀ x ∈ F, Realizes π x) : TheoremA := by
  apply theoremA_iff.mpr
  intro k hk
  rw [dimension_eq]
  apply le_of_forall_lt_imp_le_of_dense
  intro s hs
  obtain ⟨π,F,hF,hr⟩ := families k hk s hs
  exact hF.trans ((dimH_mono (t := lengths π true simultaneous)
    (fun x hx ↦ (hr x hx).mem)).trans (le_iSup (fun p ↦ dimH (lengths p true simultaneous)) π))

end PMix
