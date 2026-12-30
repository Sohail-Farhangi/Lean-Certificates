module

public import Sharp.Orbit
public import Sharp.Local
public import Sharp.Mixture

/-! # The simultaneous nested construction for all real exponents -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace Sharp

def lengths (i : ℕ) := (localAt i).L
def H := scales lengths

theorem lengths_pos (i : ℕ) : 0 < lengths i :=
  (Nat.zero_le _).trans_lt (((localAt i).m.φ_lt 0).trans_le (localAt i).hL)

theorem H_sep : Separated lengths H := scales_sep lengths
theorem H_large (i : ℕ) : i < H i := H_sep.large lengths_pos i

def blockTimes (i : ℕ) := (localAt i).m.D (blockAt i).d

def family (s : ℝ) : Set ℕ :=
  {r | ∃ i, s ≤ tag i ∧ ∃ u ∈ blockTimes i, r = H i * u}

theorem family_positive (s : ℝ) : 0 ∉ family s := by
  rintro ⟨i,_,u,hu,he⟩
  exact (Nat.mul_pos (H_sep.pos i) hu.1).ne he

theorem family_antitone : Antitone family := by
  rintro t s h r ⟨i,hi,u,hu,he⟩
  exact ⟨i,h.trans hi,u,hu,he⟩

variable {s t : ℝ}

theorem family_nice (hs : 2 < s) : Nice (family s) s := by
  apply nice_of_layout hs (fun i v => H i * (localAt i).m.φ v)
  intro i hi x y hxy
  rw [Nat.dist_mul_left]
  have he := (localAt i).m.edge (blockAt i).dp hxy
  exact ⟨⟨i,hi.le,_,he,rfl⟩,(H_large i).le.trans (Nat.le_mul_of_pos_right _ he.1)⟩

def ratio (s : ℝ) (i : ℕ) := if s ≤ tag i then alpha s / alpha (tag i) else 0
def adapted (s : ℝ) (i : ℕ) := adjust (ratio s i) (localAt i).coeffs

theorem adapted_factor (hs : 2 < s) (i : ℕ) : Factor (lengths i) (adapted s i) := by
  have hp := alpha_pos hs
  have hq := alpha_pos (tag_big i)
  apply (localAt i).factor.adjusted
  · unfold ratio; split <;> positivity
  · unfold ratio
    split
    next h => exact (div_le_one hq).mpr (alpha_mono hs h)
    next => norm_num

theorem adapted_value (i : ℕ) (hi : s ≤ tag i) {r : ℕ} (hr : r ∈ blockTimes i) :
    adapted s i r = -alpha s := by
  have hne : (r:ℤ) ≠ 0 := by exact_mod_cast hr.1.ne'
  have hq := alpha_pos (tag_big i)
  rw [adapted,adjust,ratio,ite_eq_left hi,unitFreq,ite_eq_right hne,
    mul_zero,zero_add,(localAt i).values _ hr]
  field_simp

theorem family_negative (hs : 2 < s) :
    ∃ ν : ProbabilityMeasure Torus, SymmetricLaw ν.toMeasure ∧
      ∀ r ∈ family s, hat ν r = -(alpha s:ℂ) := by
  obtain ⟨ν,_,hν,_,he⟩ := riesz_product (adapted_factor hs) H_sep
  refine ⟨ν,hν,?_⟩
  rintro _ ⟨i,hi,r,hr,rfl⟩
  have hk : (r:ℤ) ∈ band (lengths i) :=
    in_band.mpr (by simpa [lengths] using hr.2.1.le.trans (localAt i).hL)
  rw [Nat.cast_mul,he i _ hk,adapted_value i hi hr,Complex.ofReal_neg]

theorem family_extremal (hs : 2 < s) : Extremal (family s) s := by
  obtain ⟨ν,hν,he⟩ := family_negative hs
  exact extremal_of_negative hs (family_nice hs) hν he

theorem family_strict (ht : 2 < t) (h : t < s) : family s ⊂ family t := by
  refine ⟨family_antitone h.le,?_⟩
  intro he
  have hn : Nice (family s) t := Nice.mono (family_nice ht) he le_rfl
  exact h.not_ge (((family_extremal (ht.trans h)).1 t).mp hn)

/-- Section 5: one family, simultaneously for every real s>2. -/
theorem nested_main :
    ∃ R : ℝ → Set ℕ, (∀ s, 2 < s → 0 ∉ R s ∧ Extremal (R s) s) ∧
      ∀ s t, 2 < t → t < s → R s ⊂ R t :=
  ⟨family,fun s hs => ⟨family_positive s,family_extremal hs⟩,
    fun _ _ ht h => family_strict ht h⟩

/-- Theorem 1.2. -/
theorem sharp_nice (hs : 2 < s) : ∃ R : Set ℕ, 0 ∉ R ∧ Extremal R s :=
  ⟨family s,family_positive s,family_extremal hs⟩

end Sharp
