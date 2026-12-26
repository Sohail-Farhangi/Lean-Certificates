module

public import IET.ClockChart
public import IET.GainsProduct

/-!
# Unimodular transport of integer letter gains

An elementary addition is a transvection independently of word order.
Composition is flat substitution. Evaluating this lattice map on the
height vectors recovers the actual integer clock, not just its limit.
-/

@[expose] public section
noncomputable section

namespace IET.Clock

open Filter IET.Prefix
open scoped Topology

variable {ι : Type*} [DecidableEq ι]

def letter (i : ι) : ι → ℤ := Pi.single i 1

def transvection (a b : ι) (hab : a ≠ b) : (ι → ℤ) ≃+ (ι → ℤ) where
  toFun x := x + x a • letter b
  invFun x := x - x a • letter b
  left_inv x := by simp [letter,hab,Pi.single_eq_of_ne]
  right_inv x := by simp [letter,hab,Pi.single_eq_of_ne]
  map_add' x y := by rw [Pi.add_apply,add_smul]; abel

def Unimodular (w : ι → List ι) : Prop :=
  ∃ D : (ι → ℤ) ≃+ (ι → ℤ), ∀ i, D (letter i) = gain letter (w i)

theorem elementary_unimodular (a b : ι) (hab : a ≠ b) (w : ι → List ι)
    (hfixed : ∀ i, i ≠ a → w i = [i]) (hrow : w a = [a,b] ∨ w a = [b,a]) :
    Unimodular w := by
  refine ⟨transvection a b hab,?_⟩
  intro i
  change letter i + (letter i a) • letter b = _
  by_cases hi : i = a
  · subst i
    rcases hrow with he|he <;> simp [letter,gain,he,add_comm]
  · simp [letter,gain,hfixed _ hi,Pi.single_eq_of_ne (Ne.symm hi)]

theorem relabel_unimodular (σ : ι ≃ ι) : Unimodular (fun i => [σ i]) := by
  let D : (ι → ℤ) ≃+ (ι → ℤ) :=
    { toFun := fun x i => x (σ.symm i)
      invFun := fun x i => x (σ i)
      left_inv := by intro x; ext; simp
      right_inv := by intro x; ext; simp
      map_add' := by intros; rfl }
  refine ⟨D,?_⟩
  intro i
  ext j
  change letter i (σ.symm j) = _
  simp [gain,letter,Pi.single_apply,Equiv.symm_apply_eq]

theorem Unimodular.comp {v w : ι → List ι} (hv : Unimodular v) (hw : Unimodular w) :
    Unimodular (fun i => (w i).flatMap v) := by
  obtain ⟨D,hD⟩ := hv
  obtain ⟨E,hE⟩ := hw
  refine ⟨E.trans D,?_⟩
  intro i
  rw [AddEquiv.trans_apply,hE]
  dsimp only
  induction w i with
  | nil => simp [gain]
  | cons a u ih =>
    simp only [gain,List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,
      List.sum_append,map_add] at ih ⊢
    rw [ih,hD]
    rfl

theorem tower_unimodular (w : ℕ → ι → List ι) (hw : ∀ n, Unimodular (w n)) (n : ℕ) :
    Unimodular (towerWords w n) := by
  induction n with
  | zero => exact ⟨AddEquiv.refl _,fun i => by simp [towerWords,gain]⟩
  | succ n ih => exact ih.comp (hw n)

variable [Fintype ι]

theorem expand_letters (x : ι → ℤ) : ∑ i, x i • letter i = x := by
  ext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp [letter]
  · intro i _ hi
    simp [letter,Pi.single_eq_of_ne (Ne.symm hi)]
  · simp

theorem integers_word (w : ι → List ι) (D : (ι → ℤ) ≃+ (ι → ℤ))
    (hD : ∀ i, D (letter i) = gain letter (w i)) (b : ι → ℤ) (a : ι → ℤ) :
    integers (fun i => gain b (w i)) a = integers b (D a) := by
  have hb (u : List ι) : integers b (gain letter u) = gain b u := by
    simp only [gain,map_list_sum,List.map_map]
    rw [show integers b ∘ letter = b from funext (integers_single b)]
  have he := congrArg (fun x => integers b (D x)) (expand_letters a)
  rw [← he]
  simp only [map_sum,map_zsmul,hD,hb,smul_eq_mul]
  rfl

theorem word_rebase (w : ι → List ι) (hw : Unimodular w) (b : ℕ → ι → ℤ)
    (d : Dichotomy (integers ∘ b)) {s : ℕ → ℕ} (hs : StrictMono s) :
    ∃ D : (ι → ℤ) ≃+ (ι → ℤ), (∀ i, D (letter i) = gain letter (w i)) ∧
      Dichotomy (fun n => integers (fun i => gain (b (s n)) (w i))) ∧
      Relates (integers ∘ b) (fun n => integers (fun i => gain (b (s n)) (w i))) D := by
  obtain ⟨D,hD⟩ := hw
  refine ⟨D,hD,?_⟩
  have he : (fun n => integers (fun i => gain (b (s n)) (w i))) =
      (fun n => (integers (b (s n))).comp D.toAddMonoidHom) := by
    funext n
    exact AddMonoidHom.ext (integers_word w D hD _)
  rw [he]
  exact d.rebase D hs

theorem roof_word (w : ι → List ι) (D : (ι → ℤ) ≃+ (ι → ℤ))
    (hD : ∀ i, D (letter i) = gain letter (w i)) (r r' : ι → ℝ)
    (c : ℝ) (hr : ∀ i, gain r (w i) = c * r' i) (a : ι → ℤ) :
    roof r (D a) = c * roof r' a := by
  have hb (u : List ι) : roof r (gain letter u) = gain r u := by
    simp only [gain,map_list_sum,List.map_map]
    rw [show roof r ∘ letter = r from funext (roof_single r)]
  have he := congrArg (fun x => roof r (D x)) (expand_letters a)
  rw [← he]
  simp only [map_sum,map_zsmul,hD,hb,hr]
  simp only [zsmul_eq_mul]
  change (∑ i, (a i : ℝ) * (c * r' i)) = c * ∑ i, (a i : ℝ) * r' i
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem word_arrow (w : ι → List ι) (hw : Unimodular w) (b : ℕ → ι → ℤ)
    (d : Dichotomy (integers ∘ b)) {s : ℕ → ℕ} (hs : StrictMono s)
    (r r' : ι → ℝ) (c : ℝ) (hc : 0 < c) (hr : ∀ i, gain r (w i) = c * r' i) :
    ∃ D : (ι → ℤ) ≃+ (ι → ℤ), (∀ i, D (letter i) = gain letter (w i)) ∧
      Dichotomy (fun n => integers (fun i => gain (b (s n)) (w i))) ∧
      Arrow (integers ∘ b) (fun n => integers (fun i => gain (b (s n)) (w i))) D
        (roof r) (roof r') c := by
  obtain ⟨D,hD,hk,hrel⟩ := word_rebase w hw b d hs
  exact ⟨D,hD,hk,hrel,hc,roof_word w D hD r r' c hr⟩

end IET.Clock

end
