module

public import Szemeredi.Systems
public import Szemeredi.Correspondence
public import Szemeredi.MixedDefs

/-! # From multiple returns to parameters of corners in monoids and groups -/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace Szemeredi

universe u v
variable {G : Type u} [Group G] {S : Type v} [Monoid S] {k : ℕ}

/-- The base points of the cumulative pattern in B with parameter g. -/
def patternBase (θ : (Fin k → G) →* S) (B : Set S) (g : G) : Set S :=
  {x | ∀ j : Fin (k + 1), θ (prefixMap j g) * x ∈ B}

/-- Parameter density and base-point density live in different ambient monoids. -/
def patternParameters (θ : (Fin k → G) →* S) (B : Set S) (t : ℝ) : Set G :=
  {g | t < dmp (patternBase θ B g)}

def patternSystem (θ : (Fin k → G) →* S) {B : Set S}
    (μ : ProbabilityMeasure (hull B)) (hi : Invariant μ) : PSystem k G (hull B) where
  μ := μ
  prob := inferInstance
  T := fun a => shift B (θ a)
  one := fun x => by rw [map_one, shift_one]
  mul := fun a b x => by rw [map_mul, shift_mul]
  mp := fun a => hi (θ a)

theorem pattern_domination [Countable S] (θ : (Fin k → G) →* S) {B : Set S}
    (μ : ProbabilityMeasure (hull B)) (hi : Invariant μ) (g : G) :
    (patternSystem θ μ hi).corr (hit B) g ≤ dmp (patternBase θ B g) := by
  have h := pattern_bound μ hi (fun j : Fin (k+1) => θ (prefixMap j g)) Finset.univ
  simp only [Finset.mem_univ, forall_const, iInter_true] at h
  rw [PSystem.corr, PSystem.corner, ofPred_forall]
  exact h

/-- System-level conclusion at fixed constants, with no further recurrence
hypotheses required for its transfer to a combinatorial statement. -/
def SystemRich (G : Type u) [Group G] (k : ℕ) (δ ε : ℝ) (r : ℕ) (η : ℝ)
    (R Q : ℕ → ℕ) (γ : ℕ → ℝ) : Prop :=
  ∀ (X : Type v) [MeasurableSpace X] (P : PSystem k G X) (A : Set X),
    MeasurableSet A → δ ≤ P.μ.real A → Rich r η R Q γ {g | ε < P.corr A g}

variable [Countable G] {δ ε η : ℝ} {r : ℕ} {R Q : ℕ → ℕ} {γ : ℕ → ℝ}

/-- Cumulative patterns, with the same constants at every lower threshold. -/
theorem cumulative_patterns [Countable S]
    (hr : SystemRich.{u,v} G k δ ε r η R Q γ)
    (θ : (Fin k → G) →* S) (B : Set S) (hB : δ ≤ dmp B) {t : ℝ} (ht : t ≤ ε) :
    Rich r η R Q γ (patternParameters θ B t) := by
  obtain ⟨μ, hi, hm, _⟩ := attaining B
  have hd : δ ≤ (patternSystem θ μ hi).μ.real (hit B) := hB.trans hm.ge
  have h := hr (hull B) (patternSystem θ μ hi) (hit B)
    (hit_clopen B).isClosed.measurableSet hd
  apply h.mono
  intro g hg
  exact (ht.trans_lt hg).trans_le (pattern_domination θ μ hi g)

/-- The identity-homomorphism specialization in Corollary 1.4. -/
def cornerParameters (B : Set (Fin k → G)) (t : ℝ) : Set G :=
  {g | t < dmp {x : Fin k → G | ∀ j : Fin (k+1),
    (fun i : Fin k => if i.val < j.val then g * x i else x i) ∈ B}}

omit [Countable G] in
theorem corners_as_patterns (B : Set (Fin k → G)) (t : ℝ) :
    cornerParameters B t = patternParameters (MonoidHom.id _) B t := by
  have he (g : G) (x : Fin k → G) (j : Fin (k+1)) :
      (fun i : Fin k => if i.val < j.val then g * x i else x i) = prefixMap j g * x := by
    funext i
    simp only [Pi.mul_apply, prefixMap]
    split <;> simp
  simp only [cornerParameters, patternParameters, patternBase, he, MonoidHom.id_apply]

/-- Simultaneous finite-product, density and mixed conclusions for corners.
This includes the zero-threshold version, with the same ranks and bounds. -/
theorem corners (hr : SystemRich.{u,u} G k δ ε r η R Q γ) (hε : 0 < ε)
    (B : Set (Fin k → G)) (hB : δ ≤ dmp B) :
    Rich r η R Q γ (cornerParameters B ε) ∧ Rich r η R Q γ (cornerParameters B 0) := by
  rw [corners_as_patterns, corners_as_patterns]
  exact ⟨cumulative_patterns hr _ B hB le_rfl, cumulative_patterns hr _ B hB hε.le⟩

omit [Countable G] in
/-- Nonidentity parameters give k+1 distinct vertices. -/
theorem corner_vertices_injective (g : G) (hg : g ≠ 1) (x : Fin k → G) :
    Function.Injective (fun j : Fin (k+1) => prefixMap j g * x) := by
  have hs (i j : Fin (k+1)) (h : i < j) : prefixMap i g * x ≠ prefixMap j g * x := by
    intro he
    have hi : i.val < k := by omega
    have he' := congrFun (mul_right_cancel he) ⟨i.val, hi⟩
    exact hg (by simpa [prefixMap, show i.val < j.val from h] using he'.symm)
  intro i j he
  exact le_antisymm (le_of_not_gt fun h => hs j i h he.symm)
    (le_of_not_gt fun h => hs i j h he)

omit [Countable G] in
/-- In an infinite group, a list of any prescribed length can avoid a finite
set on all its nonempty increasing subproducts. -/
theorem exists_FP_avoiding [Infinite G] (n : ℕ) (D : Finset G) :
    ∃ l : List G, l.length = n ∧ ∀ x ∈ FP l, x ∉ D := by
  classical
  induction n with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    rintro _ ⟨t, ht, hn, _⟩
    exact (hn (List.sublist_nil.mp ht)).elim
  | succ n ih =>
    obtain ⟨l, hl, hbad⟩ := ih
    let F := (D ×ˢ fullFP l).image (fun p => p.1 * p.2⁻¹)
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset F
    refine ⟨a :: l, by simp [hl], ?_⟩
    rintro _ ⟨t, ht, hn, rfl⟩ hD
    rcases List.sublist_cons_iff.mp ht with hs | ⟨u, rfl, hu⟩
    · exact hbad _ ⟨t, hs, hn, rfl⟩ hD
    · have hm : u.prod ∈ fullFP l := mem_fullFP_iff.mpr ⟨u, hu, rfl⟩
      exact ha (Finset.mem_image.mpr ⟨((a :: u).prod, u.prod),
        Finset.mem_product.mpr ⟨hD, hm⟩, by simp⟩)

omit [Countable G] in
theorem IPstar.infinite [Infinite G] {D : Set G} (h : IPstar r D) : D.Infinite := by
  intro hfin
  obtain ⟨l, hl, hbad⟩ := exists_FP_avoiding r hfin.toFinset
  obtain ⟨x, hx, hxD⟩ := h l hl
  exact hbad x hx (hfin.mem_toFinset.mpr hxD)

end Szemeredi
