module

public import PMix.TrialsSplit
public import PMix.FreeDrift

/-! # Conditioning on a suffix in a finite product law -/
@[expose] public section
noncomputable section
open Finset
namespace PMix.Tree
variable {ι : Type*} [Fintype ι]

theorem Trials.swap (P : Trials ι) (b j n m : ℕ) (g : List ι → List ι → ℝ) :
    P.ev b n (fun v ↦ P.ev j m (g v)) =
    P.ev j m (fun w ↦ P.ev b n (fun v ↦ g v w)) := by
  induction n generalizing b g with
  | zero => rfl
  | succ n ih =>
    simp only [Trials.ev,Trials.ev_sum,Trials.scale]
    exact sum_congr rfl fun i _ ↦ congrArg (P.prob b i * ·)
      (ih (b+1) (fun v ↦ g (i::v)))

theorem Trials.reverse_split (P : Trials ι) (j n m : ℕ) (f : List ι → ℝ) :
    P.ev j (n+m) f =
    P.ev (j+n) m (fun w ↦ P.ev j n (fun v ↦ f (v ++ w))) := by
  rw [P.split]
  exact P.swap _ _ _ _ (fun v w ↦ f (v ++ w))

theorem Dictionary.min_weight (P : Dictionary ι) :
    ∃ p : ℝ, 0 < p ∧ ∀ i, p ≤ P.free i := by
  obtain ⟨a,_,ha⟩ := exists_min_image univ P.free ⟨P.period,mem_univ _⟩
  exact ⟨P.free a,P.pos a,fun i ↦ ha i (mem_univ _)⟩

theorem Dictionary.single_lower (P : Dictionary ι) {p : ℝ} (hp : 0 < p)
    (he : ∀ i, p ≤ P.free i) (j : ℕ) (w : List ι)
    (g : List ι → ℝ) (hg : ∀ v, 0 ≤ g v) (hw : 1 ≤ g w) :
    p^w.length ≤ P.iid.ev j w.length g := by
  induction w generalizing j g with
  | nil => exact le_trans (pow_zero _).le hw
  | cons i w ih =>
    rw [List.length_cons,pow_succ',Trials.ev]
    have ht (a : ι) : 0 ≤ P.iid.ev (j+1) w.length (fun v ↦ g (a::v)) :=
      (P.iid.const _ _ (0:ℝ)).symm.le.trans (P.iid.mono fun v _ ↦ hg (a::v))
    apply le_trans _ (single_le_sum (f := fun a ↦ P.iid.prob j a *
      P.iid.ev (j+1) w.length (fun v ↦ g (a::v)))
      (fun a _ ↦ mul_nonneg (P.iid.nonneg _ _) (ht a)) (mem_univ i))
    exact mul_le_mul (he i) (ih (j+1) (fun v ↦ g (i::v)) (fun v ↦ hg _) hw)
      (by positivity) (P.pos i).le

end PMix.Tree
