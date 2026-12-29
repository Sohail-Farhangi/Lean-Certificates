module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp

/-!
# Orthogonality on a finite interval of frequencies

Band h F says F is a linear combination of the characters 0 through
h − 1. Translates on disjoint intervals are orthogonal. We will use
the resulting sum of squares for both exact copies and error terms.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter
open scoped Topology ComplexConjugate InnerProductSpace

abbrev T := UnitAddCircle
abbrev haar : Measure T := AddCircle.haarAddCircle
scoped notation "Wave" => (RankOne.T → ℂ)
def char (k : ℤ) : Wave := fourier k
def coord : Wave := char 1
def diff : Wave := 1 - coord

@[simp] theorem char_zero : char 0 = 1 := by ext x; exact fourier_zero
@[simp] theorem char_norm (k : ℤ) (x : T) : ‖char k x‖ = 1 := by
  simp [char,fourier_apply]
@[simp] theorem coord_norm (x : T) : ‖coord x‖ = 1 := char_norm 1 x
@[fun_prop] theorem char_cont (k : ℤ) : Continuous (char k) := (fourier k).continuous
@[fun_prop] theorem coord_cont : Continuous coord := char_cont _
@[fun_prop] theorem diff_cont : Continuous diff := continuous_const.sub coord_cont

lemma char_add (m n : ℤ) : char (m+n) = char m * char n := by
  funext x; exact fourier_add
lemma char_nat (k : ℕ) (x : T) : char k x = coord x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ,char_add,Pi.mul_apply,ih,pow_succ]; rfl

lemma ck_int {V : Type*} [NormedAddCommGroup V] {f : T → V} (h : Continuous f) :
    Integrable f haar := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

def pair (f g : Wave) : ℂ := ∫ x, conj (f x) * g x ∂haar
def mass (f : Wave) : ℝ := ∫ x, ‖f x‖^2 ∂haar

lemma pair_self (f : Wave) : pair f f = (mass f : ℂ) := by
  unfold pair mass
  rw [← integral_complex_ofReal]
  simp only [Complex.conj_mul',Complex.ofReal_pow]

lemma pair_char (i j : ℤ) : pair (char i) (char j) = if i=j then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := (1:ℝ)) j) i
  simpa [pair,char,fourierCoeff,fourier_neg,Pi.single_apply,eq_comm] using h

lemma pair_add_left {f g h : Wave} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) : pair (f+g) h = pair f h + pair g h := by
  simp only [pair,Pi.add_apply,map_add,add_mul]
  rw [integral_add (ck_int (by fun_prop)) (ck_int (by fun_prop))]
lemma pair_add_right {f g h : Wave} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) : pair f (g+h) = pair f g + pair f h := by
  simp only [pair,Pi.add_apply,mul_add]
  rw [integral_add (ck_int (by fun_prop)) (ck_int (by fun_prop))]
lemma pair_smul_left (c : ℂ) (f g : Wave) : pair (c • f) g = conj c * pair f g := by
  simp only [pair,Pi.smul_apply, smul_eq_mul, map_mul,mul_assoc,integral_const_mul]
lemma pair_smul_right (c : ℂ) (f g : Wave) : pair f (c • g) = c * pair f g := by
  simp only [pair,Pi.smul_apply,smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

lemma mass_smul (c : ℂ) (f : Wave) : mass (c • f) = ‖c‖^2 * mass f := by
  simp only [mass,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,integral_const_mul]

lemma mass_shift (k : ℤ) (f : Wave) : mass (char k*f) = mass f := by
  simp only [mass,Pi.mul_apply,norm_mul,char_norm,one_mul]

lemma mass_one : mass 1 = 1 := by simp [mass]
lemma mass_diff : mass diff = 2 := by
  apply Complex.ofReal_injective
  rw [← pair_self, show diff = char 0 + (-1:ℂ) • char 1 by
    simp [diff,coord,sub_eq_add_neg]]
  rw [pair_add_left (char_cont _) (by fun_prop) (by fun_prop),
    pair_add_right (char_cont _) (char_cont _) (by fun_prop),pair_smul_left,
    pair_add_right (char_cont _) (char_cont _) (by fun_prop),pair_smul_right,pair_smul_right]
  norm_num [pair_char,-char_zero]

lemma pair_sum {ι : Type} (s : Finset ι) (F : ι → Wave) (hc : ∀ i, Continuous (F i)) :
    pair (∑ i ∈ s, F i) (∑ i ∈ s, F i) = ∑ i ∈ s, ∑ j ∈ s, pair (F i) (F j) := by
  simp only [pair, Finset.sum_apply, map_sum, Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum]
  · rw [Finset.sum_comm (f := fun i j ↦ ∫ x, conj (F i x) * F j x ∂haar)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    intro j _
    exact ck_int (by fun_prop)
  · intro i _
    exact ck_int (by fun_prop)

lemma mass_sum {ι : Type} [Fintype ι] (F : ι → Wave) (hc : ∀ i, Continuous (F i))
    (horth : ∀ i j, i ≠ j → pair (F i) (F j) = 0) :
    mass (∑ i, F i) = ∑ i, mass (F i) := by
  classical
  apply Complex.ofReal_injective
  rw [← pair_self, pair_sum _ _ hc,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · exact pair_self _
  · exact fun j _ h ↦ horth i j h.symm
  · simp

/-- Support in the half-open interval [0,h) of Fourier frequencies. -/
inductive Band (h : ℕ) : Wave → Prop where
  | atom (i : ℕ) (hi : i < h) : Band h (char i)
  | zero : Band h 0
  | add {f g} : Band h f → Band h g → Band h (f+g)
  | smul (c : ℂ) {f} : Band h f → Band h (c • f)

namespace Band

variable {f g : Wave} {h k t : ℕ}

lemma cont (hf : Band h f) : Continuous f := by
  induction hf with
  | atom i _ => exact char_cont _
  | zero => exact continuous_const
  | add _ _ hf hg => exact hf.add hg
  | smul c _ hf => exact hf.const_smul _

lemma one (hh : 0 < h) : Band h 1 := by simpa using atom (h:=h) 0 hh
lemma mono (hf : Band h f) (le : h ≤ k) : Band k f := by
  induction hf with
  | atom i hi => exact atom i (hi.trans_le le)
  | zero => exact zero
  | add _ _ a b => exact add a b
  | smul c _ a => exact smul c a

lemma sub (hf : Band h f) (hg : Band h g) : Band h (f-g) := by
  simpa [sub_eq_add_neg] using hf.add (hg.smul (-1))

lemma sum {ι : Type} {s : Finset ι} {P : ι → Wave}
    (ha : ∀ i ∈ s, Band h (P i)) : Band h (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (ha i (by simp)).add (ih fun j hj ↦ ha j (by simp [hj]))

lemma shift (hf : Band h f) (i : ℕ) (hi : i+h ≤ t) : Band t (char i*f) := by
  induction hf with
  | atom j hj =>
    rw [← char_add,← Nat.cast_add]
    exact atom _ (by omega)
  | zero => rw [mul_zero]; exact zero
  | add _ _ a b => rw [mul_add]; exact add a b
  | smul c _ a => rw [mul_smul_comm]; exact smul c a

lemma mul (hf : Band h f) (hg : Band k g) (ht : h+k ≤ t+1) : Band t (f*g) := by
  induction hf with
  | atom i hi => exact hg.shift i (by omega)
  | zero => rw [zero_mul]; exact zero
  | add _ _ a b => rw [add_mul]; exact add a b
  | smul c _ a => rw [smul_mul_assoc]; exact smul c a

lemma difference : Band 2 diff := by
  exact (one (by decide : 0 < 2)).sub (by simpa [coord] using atom (h:=2) 1 (by decide))

lemma atom_orth (hg : Band k g) (a j : ℕ) (hp : a < j ∨ j+k ≤ a) :
    pair (char a) (char j*g) = 0 := by
  induction hg with
  | atom b hb =>
    rw [← char_add, pair_char, ite_eq_right (by omega)]
  | zero => simp [pair]
  | add f₁ f₂ i₁ i₂ =>
    rw [mul_add, pair_add_right (char_cont _) ((char_cont _).mul f₁.cont)
      ((char_cont _).mul f₂.cont),i₁,i₂,add_zero]
  | smul c _ a => rw [mul_smul_comm,pair_smul_right,a,mul_zero]

theorem orth (hf : Band h f) (hg : Band k g) (i j : ℕ)
    (hd : i+h ≤ j ∨ j+k ≤ i) : pair (char i*f) (char j*g) = 0 := by
  induction hf with
  | atom a ha =>
    rw [← char_add,← Nat.cast_add]
    exact hg.atom_orth _ j (by omega)
  | zero => simp [pair]
  | add f₁ f₂ i₁ i₂ =>
    rw [mul_add,pair_add_left ((char_cont _).mul f₁.cont) ((char_cont _).mul f₂.cont)
      ((char_cont _).mul hg.cont),i₁,i₂,add_zero]
  | smul c _ a => rw [mul_smul_comm,pair_smul_left,a,mul_zero]

theorem mass_disjoint {ι : Type} [Fintype ι] (a : ι → ℕ) {F : ι → Wave}
    (hf : ∀ i, Band h (F i))
    (hd : ∀ i j, i ≠ j → a i+h ≤ a j ∨ a j+h ≤ a i) :
    mass (∑ i, char (a i)*F i) = ∑ i, mass (F i) := by
  rw [mass_sum _ (fun i ↦ (char_cont _).mul (hf i).cont)
    (fun i j hij ↦ (hf i).orth (hf j) _ _ (hd i j hij))]
  simp only [mass_shift]

end Band
end RankOne
