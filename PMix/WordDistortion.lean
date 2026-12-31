module

public import PMix.MatrixAction
public import PMix.Distortion
public import PMix.CodeLimit

/-! # A single distortion estimate for every concatenation -/
@[expose] public section
noncomputable section
open PMix.SectionMap MeasureTheory Set Matrix
open scoped Matrix
namespace PMix.Tree.Branches

variable {I : Type*} {k : ℕ} {S : Branches I (Fin k → ℝ)}
  {A : I → Matrix (Fin k) (Fin k) ℝ} {δ : ℝ}

structure LinearBranches (S : Branches I (Fin k → ℝ))
    (A : I → Matrix (Fin k) (Fin k) ℝ) (δ : ℝ) : Prop where
  positive : 0 < δ
  compact : IsSigmaCompact S.base
  simple : S.base ⊆ simplex k
  inside : ∀ x ∈ S.base, ∀ j, δ ≤ x j
  proj : ∀ a, EqOn (S.branch a) (project (A a)) (closure S.base)
  cols : ∀ a, PositiveColumns (A a)

def wordMatrix (A : I → Matrix (Fin k) (Fin k) ℝ) (w : List I) := (w.map A).prod

namespace LinearBranches

theorem cols_word (H : S.LinearBranches A δ) (w : List I) :
    PositiveColumns (wordMatrix A w) := by
  induction w with
  | nil => exact PositiveColumns.one
  | cons i w ih => exact (H.cols i).mul ih

theorem simple_closure (H : S.LinearBranches A δ) : closure S.base ⊆ simplex k := by
  have hc : IsClosed (simplex k) := by
    have he : simplex k = Ici (0 : Fin k → ℝ) ∩ {x : Fin k → ℝ | ∑ i, x i = 1} := rfl
    rw [he]
    exact isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)
  exact closure_minimal H.simple hc

theorem act_eq_closed (H : S.LinearBranches A δ) (w : List I)
    {x : Fin k → ℝ} (hx : x ∈ closure S.base) :
    S.act w x = project (wordMatrix A w) x := by
  induction w with
  | nil => simp [act, wordMatrix, project, mass, (H.simple_closure hx).2]
  | cons i w ih =>
    rw [act, Function.comp_apply, H.proj i (S.act_maps w hx), ih, (H.cols_word w).compose (H.simple_closure hx)]
    rfl

theorem act_eq (H : S.LinearBranches A δ) (w : List I) {x : Fin k → ℝ} (hx : x ∈ S.base) :
    S.act w x = project (wordMatrix A w) x :=
  H.act_eq_closed _ (subset_closure hx)

theorem image (H : S.LinearBranches A δ) (w : List I) :
    project (wordMatrix A w) '' S.base = S.U w :=
  Set.image_congr fun _ hx ↦ (H.act_eq w hx).symm

theorem image_U (H : S.LinearBranches A δ) (w v : List I) :
    project (wordMatrix A w) '' S.U v = S.U (w ++ v) := by
  have h : project (wordMatrix A w) '' S.U v = S.act w '' S.U v :=
    Set.image_congr fun _ hx ↦ (H.act_eq w (S.U_subset v hx)).symm
  rw [h, U, U, act_append, image_comp]

theorem volume_distortion (H : S.LinearBranches A δ) (w v : List I) :
    (coneVolume k).real (S.U w) * (coneVolume k).real (S.U v) ≤
      δ⁻¹ ^ k * (coneVolume k).real S.base * (coneVolume k).real (S.U (w ++ v)) := by
  have hw := H.cols_word w
  rw [← H.image w, ← H.image_U w v]
  exact distortion hw.nonneg hw.col hw.det H.positive H.simple H.inside S.nonempty
    (S.U_subset v) (by rw [← S.U_nil]; exact S.U_measurable H.compact []) (S.U_measurable H.compact v)
    (by rw [H.image]; exact S.U_measurable H.compact w)
    (by rw [H.image_U]; exact S.U_measurable H.compact _)

theorem volume_lower (H : S.LinearBranches A δ) (w : List I)
    {r : ℝ} (hr : 0 < r) (hm : ∀ x ∈ S.base, mass (wordMatrix A w) x ≤ r) :
    r⁻¹ ^ k * (coneVolume k).real S.base ≤ (coneVolume k).real (S.U w) := by
  have hw := H.cols_word w
  rw [← H.image w]
  exact lower_real H.simple (by rw [← S.U_nil]; exact S.U_measurable H.compact [])
    (by rw [H.image]; exact S.U_measurable H.compact w) hw.nonneg hw.col hw.det hr hm

end LinearBranches
end PMix.Tree.Branches
