module
public import Szemeredi.Correspondence
public import Szemeredi.Coin
public import Szemeredi.Forbidden
public import Mathlib.Algebra.PresentedMonoid.Basic

/-! # Strict pullback in the quotient with ac = c

The auxiliary action on partial binary sequences replaces the zeroth
entry by a blank on reading c. This proves the required separation in
the quotient without having to formalize a rewriting algorithm. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Szemeredi.QuotientExample

abbrev S := FreeMonoid (Fin 3)
def a : S := FreeMonoid.of 0
def c : S := FreeMonoid.of 1
def d : S := FreeMonoid.of 2
def rel (u v : S) := u = a * c ∧ v = c
abbrev H := PresentedMonoid rel
def π : S →* H := PresentedMonoid.mk rel

theorem onto : Function.Surjective π := PresentedMonoid.surjective_mk
instance : Countable S := FreeMonoid.toList.injective.countable
instance : Countable H := onto.countable

theorem relation : π a * π c = π c := by
  rw [← map_mul]
  exact PresentedMonoid.mk_eq_mk_of_rel (rels := rel) ⟨rfl,rfl⟩

abbrev Y := ℕ → Bool
abbrev Z := ℕ → Option Bool

def act : Fin 3 → Function.End Y
  | 0 => fun x n => if n = 0 then !(x n) else x n
  | 1 => id
  | 2 => fun x n => x (n+1)

def partialAct : Fin 3 → Function.End Z
  | 0 => fun x n => if n = 0 then (x n).map Bool.not else x n
  | 1 => fun x n => if n = 0 then none else x n
  | 2 => fun x n => x (n+1)

def U : S →* Function.End Y := FreeMonoid.lift act

def V : H →* Function.End Z := PresentedMonoid.lift partialAct (rels := rel) (by
  rintro _ _ ⟨rfl,rfl⟩
  funext n i
  change (if i = 0 then (if i = 0 then none else n i).map Bool.not else
    (if i = 0 then none else n i)) = (if i = 0 then none else n i)
  split <;> simp_all)

def fits (x : Y) (y : Z) : Prop := ∀ j, y j = none ∨ y j = some (x j)

theorem simulates (w : S) {x : Y} {y : Z} (h : fits x y) :
    fits (U w x) (V (π w) y) := by
  induction w using FreeMonoid.inductionOn generalizing x y with
  | one => simp only [map_one]; exact h
  | mul u v hu hv =>
    simp only [map_mul]
    exact hu (hv h)
  | of i =>
    change fits (act i x) (partialAct i y)
    intro j
    fin_cases i
    · by_cases hj : j = 0
      · subst j
        rcases h 0 with hj' | hj' <;> simp [act,partialAct,hj']
      · simpa [act,partialAct,hj] using h j
    · by_cases hj : j = 0
      · simp [partialAct,hj]
      · simpa [act,partialAct,hj] using h j
    · exact h (j+1)

theorem no_blanks (w : S) {y : Z} (h : ∀ j, 0 < j → y j ≠ none) :
    ∀ j, 0 < j → V (π w) y j ≠ none := by
  induction w using FreeMonoid.inductionOn generalizing y with
  | one => simp only [map_one]; exact h
  | mul u v hu hv =>
    simp only [map_mul]
    exact hu (hv h)
  | of i =>
    intro j hj
    change partialAct i y j ≠ none
    fin_cases i
    · simpa [partialAct,hj.ne'] using h j hj
    · simpa [partialAct,hj.ne'] using h j hj
    · exact h (j+1) (by omega)

def target (z : Y) : Set H := π '' {w : S | U w z 0 = true}

theorem reads {z : Y} {h : H} (hh : h ∈ target z) :
    V h (some ∘ z) 0 = none ∨ V h (some ∘ z) 0 = some true := by
  obtain ⟨w,hw,rfl⟩ := hh
  change U w z 0 = true at hw
  rw [← hw]
  exact simulates w (y := some ∘ z) (x := z) (fun _ => Or.inr rfl) 0

theorem separated (z : Y) (t : H) (h : π d * t ∈ target z) :
    π a * π d * t ∉ target z := by
  intro h'
  obtain ⟨w,rfl⟩ := onto t
  have H₁ := reads h
  have H₂ := reads h'
  rw [map_mul] at H₁
  rw [map_mul,map_mul] at H₂
  let y := V (π w) (some ∘ z)
  have hy : y 1 ≠ none := no_blanks w (y := some ∘ z) (by simp) 1 (by decide)
  change y 1 = none ∨ y 1 = some true at H₁
  change (y 1).map Bool.not = none ∨ (y 1).map Bool.not = some true at H₂
  rw [H₁.resolve_left hy] at H₂
  simp at H₂


/-- Concatenate a list of all finite words, including empty words. -/
theorem universal : ∃ z : Y, ∀ x : Y, ∀ k : ℕ, ∃ n : ℕ, ∀ j < k, z (j+n) = x j := by
  classical
  obtain ⟨e,he⟩ := exists_surjective_nat (List Bool)
  let b (n : ℕ) := ∑ i ∈ Finset.range n, (e i).length
  have mono : Monotone b := monotone_nat_of_le_succ (by
    intro n
    simp [b, Finset.sum_range_succ])
  let z : Y := fun i => decide (∃ n j, j < (e n).length ∧ i = j + b n ∧ (e n)[j]? = some true)
  have sep (u v i j : ℕ) (hi : i < (e u).length) (heq : i + b u = j + b v) : v ≤ u := by
    by_contra! hv
    have h := mono (show u+1 ≤ v from hv)
    rw [show b (u+1) = b u + (e u).length from Finset.sum_range_succ _ _] at h
    omega
  refine ⟨z,?_⟩
  intro x k
  obtain ⟨n,hn⟩ := he (List.ofFn (fun i : Fin k => x i.val))
  refine ⟨b n,?_⟩
  intro j hj
  have hjn : j < (e n).length := by simpa [hn] using hj
  have hget : (e n)[j]? = some (x j) := by
    rw [List.getElem?_eq_getElem hjn]
    simp [hn]
  apply Bool.eq_iff_iff.mpr
  simp only [z,decide_eq_true_eq]
  constructor
  · rintro ⟨u,i,hi,heq,hv⟩
    have e1 := sep _ _ _ _ hjn heq
    have e2 := sep _ _ _ _ hi heq.symm
    have : u = n := by omega
    subst u
    have : i = j := by omega
    subst i
    exact Option.some.inj (hget.symm.trans hv)
  · intro hx
    exact ⟨n,j,hjn,rfl,by rw [hget,hx]⟩

theorem depends (w : S) (j : ℕ) : ∃ i : ℕ, ∀ x y : Y, x i = y i → U w x j = U w y j := by
  induction w using FreeMonoid.inductionOn generalizing j with
  | one => exact ⟨j, fun x y he => he⟩
  | of i =>
    change ∃ n, ∀ x y : Y, x n = y n → act i x j = act i y j
    fin_cases i
    · exact ⟨j,fun x y he => by simp only [act,he]⟩
    · exact ⟨j,fun x y he => he⟩
    · exact ⟨j+1,fun x y he => he⟩
  | mul a b ha hb =>
    obtain ⟨l,hl⟩ := ha j
    obtain ⟨i,hi⟩ := hb l
    rw [map_mul]
    exact ⟨i,fun x y he => hl _ _ (hi x y he)⟩

theorem translate (n : ℕ) (z : Y) (j : ℕ) : U (d^n) z j = z (j+n) := by
  induction n generalizing j with
  | zero => rw [pow_zero, map_one, Nat.add_zero]; rfl
  | succ n ih =>
    rw [pow_succ',map_mul]
    change U (d^n) z (j+1) = _
    rw [ih, show j+1+n = j+n.succ by omega]

theorem preserves (w : S) : MeasurePreserving (U w)
    (Coin.law : Measure Y) (Coin.law : Measure Y) := by
  induction w using FreeMonoid.inductionOn with
  | one => rw [map_one]; exact MeasurePreserving.id _
  | of i =>
    change MeasurePreserving (act i) _ _
    fin_cases i
    · exact Coin.first_flip
    · exact MeasurePreserving.id _
    · exact Coin.shift
  | mul a b ha hb => rw [map_mul]; exact ha.comp hb

theorem strict_pullback : ∃ B : Set H, dmp B = 0 ∧ dmp (π ⁻¹' B) = 1/2 := by
  obtain ⟨z,hz⟩ := universal
  refine ⟨target z, forbidden_zero relation (separated z), le_antisymm ?_ ?_⟩
  · apply forbidden_half (x := d) (y := a * d)
    intro t hu hv
    simp only [mem_preimage, map_mul] at hu hv
    exact separated z _ hu hv
  · rw [← Coin.fair]
    apply name_bound (Coin.law : Measure Y) (fun w => U w)
      (fun x => by rw [map_one]; rfl) (fun s t x => by rw [map_mul]; rfl) preserves
      ((measurable_pi_apply 0) (measurableSet_singleton true))
    intro x F hf
    choose i hi using fun w => depends w 0
    obtain ⟨n,hn⟩ := hz x (F.sup i + 1)
    refine ⟨d^n,fun w hw => ⟨w * d^n,?_,rfl⟩⟩
    change U (w * d^n) z 0 = true
    rw [map_mul]
    change U w (U (d^n) z) 0 = true
    rw [hi w _ x (by rw [translate]; exact hn _ (Nat.lt_succ_of_le (Finset.le_sup hw)))]
    exact hf _ hw

end Szemeredi.QuotientExample
