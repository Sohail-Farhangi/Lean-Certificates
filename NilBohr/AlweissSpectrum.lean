module

public import NilBohr.AlweissSpectrumBase
public import Mathlib.Topology.Algebra.Group.ZPow

/-!
# The rank of eigenvalues on a tower of circle extensions

For a fixed vector of frequencies we consider all integer rows evaluating
to eigenvalues. At one step of the tower we cancel the vertical increment
of each eigenfunction against that of a fixed pivot. The new eigenfunctions
descend to the base system. Thus the dimension of the span of these rows
increases by at most one per step.
-/

@[expose] public section
noncomputable section
namespace NilBohr.Alweiss

open Function Set

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {N : ℕ}

theorem rowValue_sub (a : Torus N) (w w' : Fin N → ℤ) (m n : ℤ) :
    rowValue a (m • w - n • w') = m • rowValue a w - n • rowValue a w' := by
  simp [rowValue, Finset.smul_sum, sub_smul, mul_smul, Finset.sum_sub_distrib]

theorem realRow_sub (w w' : Fin N → ℤ) (m n : ℤ) :
    realRow (m • w - n • w') = (m : ℝ) • realRow w - (n : ℝ) • realRow w' := by
  ext i
  simp [realRow]

theorem IsEigen.sub {T : X ≃ₜ X} {u v : UnitAddCircle} {f g : X → UnitAddCircle}
    (hf : IsEigen T u f) (hg : IsEigen T v g) (m n : ℤ) :
    IsEigen T (m • u - n • v) (fun z => m • f z - n • g z) := by
  refine ⟨((continuous_zsmul m).comp hf.1).sub ((continuous_zsmul n).comp hg.1), ?_⟩
  intro z
  dsimp only
  rw [hf.2, hg.2, smul_add, smul_add]
  abel

theorem eigen_descend [CompactSpace Z] [T2Space Y] {R : Z ≃ₜ Z}
    (q : Z → Y) (hq : Continuous q) (R' : range q ≃ₜ range q)
    (hs : Semiconj (rangeFactorization q) R R')
    {u : UnitAddCircle} {f : Z → UnitAddCircle} (hf : IsEigen R u f)
    (h : ∀ z w, q z = q w → f z = f w) :
    ∃ f' : range q → UnitAddCircle, IsEigen R' u f' := by
  let p := rangeFactorization q
  have hp : Surjective p := rangeFactorization_surjective
  have hc : Continuous p := hq.rangeFactorization
  choose g hg using (show Surjective p from hp)
  have he (z : Z) : f (g (p z)) = f z := h _ _ (congrArg Subtype.val (hg (p z)))
  refine ⟨f ∘ g, ?_, ?_⟩
  · apply (hc.isClosedMap.isQuotientMap hc hp).continuous_iff.mpr
    rw [show (f ∘ g) ∘ p = f from funext he]
    exact hf.1
  intro y
  obtain ⟨z, rfl⟩ := hp y
  change f (g (R' (p z))) = f (g (p z)) + u
  rw [← show p (R z) = R' (p z) from hs z, he, he, hf.2]

theorem one_step [CompactSpace Z] [T2Space X] [T2Space Y]
    {R : Z ≃ₜ Z} {T : X ≃ₜ X} {g : Z → X} (hg : Submodel R T g) (z₀ : Z)
    (p : X → Y) (hp : Continuous p) (τ : UnitAddCircle → X → X)
    (hτ : Continuous (uncurry τ)) (h0 : ∀ x, τ 0 x = x)
    (hadd : ∀ a b x, τ (a+b) x = τ a (τ b x)) (ht : ∀ a x, τ a (T x) = T (τ a x))
    (hfib : ∀ x y, p x = p y → ∃ a, τ a x = y)
    (R' : range (p ∘ g) ≃ₜ range (p ∘ g))
    (hs : Semiconj (rangeFactorization (p ∘ g)) R R')
    {a : Torus N} {D : ℕ} (hb : SpectrumBound R' a D) :
    SpectrumBound R a (D + 1) := by
  classical
  obtain ⟨W, hW, hbound⟩ := hb
  have eliminate (w : Fin N → ℤ) (f : Z → UnitAddCircle) (hf : IsEigen R (rowValue a w) f)
      (h : ∀ z y, p (g z) = p (g y) → f z = f y) : realRow w ∈ W := by
    obtain ⟨f', hf'⟩ := eigen_descend (p ∘ g) (hp.comp hg.cont) R' hs hf h
    exact hbound w f' hf'
  have undo (U : Submodule ℝ (Fin N → ℝ)) (w : Fin N → ℤ) (m : ℤ) (hm : m ≠ 0)
      (h : (m : ℝ) • realRow w ∈ U) : realRow w ∈ U := by
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    simpa only [inv_smul_smul₀ hm'] using U.smul_mem (m : ℝ)⁻¹ h
  by_cases hpivot : ∃ (v : Fin N → ℤ) (f : Z → UnitAddCircle) (r s : ℤ),
      IsEigen R (rowValue a v) f ∧ r ≠ 0 ∧ s ≠ 0 ∧ Vertical g τ f r s
  · obtain ⟨v, l, r, s, hl, _, hs', hvert⟩ := hpivot
    let U := W ⊔ Submodule.span ℝ {realRow v}
    have hW' : W ≤ U := le_sup_left
    have hv : realRow v ∈ U := (le_sup_right : Submodule.span ℝ {realRow v} ≤ U)
      (Submodule.subset_span (Set.mem_singleton _))
    refine ⟨U, ?_, ?_⟩
    · have hd : Module.finrank ℝ (Submodule.span ℝ {realRow v}) ≤ 1 := by
        simpa using (finrank_span_le_ncard (R := ℝ) {realRow v} (finite_singleton _))
      have hh := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℝ {realRow v})
      unfold U
      omega
    intro w f hf
    obtain ⟨m, n, hm, hmn⟩ := vertical_relation hg z₀ τ hτ h0 hadd ht hf.1 hf.2
    have hnew : IsEigen R (rowValue a ((s*m) • w - (n*r) • v))
        (fun z => (s*m) • f z - (n*r) • l z) := by
      rw [rowValue_sub]
      exact hf.sub hl _ _
    have h := eliminate _ _ hnew (by
      intro z y he
      obtain ⟨b, hb⟩ := hfib _ _ he
      have heq : (s*m) • (f y - f z) = (n*r) • (l y - l z) := by
        rw [mul_smul, mul_smul, hmn b z y hb, hvert b z y hb, smul_comm]
      rw [smul_sub, smul_sub] at heq
      exact (sub_eq_sub_iff_sub_eq_sub.mp heq).symm)
    rw [realRow_sub] at h
    apply undo U w (s*m) (mul_ne_zero hs' hm)
    simpa only [sub_add_cancel] using U.add_mem (hW' h) (U.smul_mem ((n*r : ℤ) : ℝ) hv)
  refine ⟨W, hW.trans (Nat.le_succ _), ?_⟩
  intro w f hf
  obtain ⟨m, n, hm, hmn⟩ := vertical_relation hg z₀ τ hτ h0 hadd ht hf.1 hf.2
  have hn : n = 0 := Classical.byContradiction fun hn => hpivot ⟨w, f, m, n, hf, hm, hn, hmn⟩
  have hnew : IsEigen R (rowValue a (m • w - (0 : ℤ) • w))
      (fun z => m • f z - (0 : ℤ) • f z) := by
    rw [rowValue_sub]
    exact hf.sub hf _ _
  have h := eliminate _ _ hnew (by
    intro z y he
    obtain ⟨b, hb⟩ := hfib _ _ he
    have hz := hmn b z y hb
    simp only [hn, zero_smul, smul_sub, sub_eq_zero] at hz
    simp [hz])
  rw [realRow_sub, Int.cast_zero, zero_smul, sub_zero] at h
  exact undo W w m hm h

/-- Each circle layer contributes at most one independent eigenvalue, even
after passing to a minimal subsystem of the tower. -/
theorem CircleTower.spectrum {X : Type} [TopologicalSpace X] [hX : T2Space X]
    {T : X ≃ₜ X} {k : ℕ} (h : CircleTower k X T)
    {Z : Type} [TopologicalSpace Z] [CompactSpace Z] {R : Z ≃ₜ Z} {g : Z → X}
    (hg : Submodel R T g) (z₀ : Z) {s t : Prefix} (hind : IndependentTail s t) :
    SpectrumBound R (torusPoint t.len t.freq) (s.len + k) := by
  revert hX Z
  induction h with
  | base T =>
    intro _ Z _ _ R g hg z₀
    have : Subsingleton Z := ⟨fun a b => hg.inj (Subsingleton.elim (g a) (g b))⟩
    exact spectrum_base R z₀ hind
  | @step k X Y _ _ _ _ T S h _ ih =>
    intro _ Z _ _ R g hg z₀
    obtain ⟨p, τ, hp, hsemi, hτ, h0, hadd, ht, hfib⟩ := h
    have hq : Continuous (p ∘ g) := hp.comp hg.cont
    have hqs : Semiconj (p ∘ g) R S := by
      intro z
      exact (congrArg p (hg.intertwines z)).trans (hsemi (g z))
    obtain ⟨R', hR', hs⟩ := minimal_image R hg.minimal S hq hqs
    let : CompactSpace (range (p ∘ g)) := isCompact_iff_compactSpace.mp (isCompact_range hq)
    have hb := ih hR' (rangeFactorization (p ∘ g) z₀)
    exact one_step hg z₀ p hp τ hτ h0 hadd ht hfib R' hs hb

end NilBohr.Alweiss
