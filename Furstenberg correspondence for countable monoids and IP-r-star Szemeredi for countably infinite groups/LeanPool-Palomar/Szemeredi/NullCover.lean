module

public import Szemeredi.Amenable
public import Szemeredi.Density

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology BoundedContinuousFunction
namespace Szemeredi.Amenable
variable {S : Type*} [Monoid S] [TopologicalSpace S] [DiscreteTopology S]

/-!
# The two-syndetic null cover

This proof uses the support functions of the closed convex orbit hulls
of means. The support function is just the supremum over all translates
of a bounded observable. Minimizing these functions simultaneously
supplies the extremality property needed for nullity.
-/

/-- Composition of means, evaluated by first averaging the right variable. -/
def blend (m q : Mean S) : Mean S where
  M :=
    { toFun := fun f => m.M (smooth q f)
      map_add' := by
        intro f g
        rw [← map_add]
        apply congrArg m.M
        ext a
        change q.M (tr a (f + g)) = q.M (tr a f) + q.M (tr a g)
        rw [← map_add]
        rfl
      map_smul' := by
        intro d f
        simp only [RingHom.id_apply]
        rw [← map_smul]
        apply congrArg m.M
        ext a
        change q.M (tr a (d • f)) = d • q.M (tr a f)
        rw [← map_smul]
        rfl }
  normed := by
    have h : smooth q 1 = 1 := by
      ext a
      exact q.normed
    exact (congrArg m.M h).trans m.normed
  mono := fun _ _ h => m.mono _ _ fun a => q.mono _ _ fun t => h (a*t)

def supportValue (p : Mean S) (f : S →ᵇ ℝ) : ℝ :=
  sSup (range fun s => p.M (tr s f))

theorem le_supportValue (p : Mean S) (f : S →ᵇ ℝ) (s : S) :
    p.M (tr s f) ≤ supportValue p f := by
  refine le_csSup ⟨‖f‖,?_⟩ (mem_range_self s)
  rintro _ ⟨t,rfl⟩
  exact (le_abs_self _).trans ((p.bound _).trans (f.norm_compContinuous_le _))

theorem supportValue_le (p : Mean S) (f : S →ᵇ ℝ) {b : ℝ}
    (h : ∀ s, p.M (tr s f) ≤ b) : supportValue p f ≤ b := by
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨t,rfl⟩
  exact h t

theorem tr_tr (a b : S) (f : S →ᵇ ℝ) : tr b (tr a f) = tr (a*b) f := by
  ext x
  simp only [tr_apply,mul_assoc]

theorem blend_le (m p : Mean S) : supportValue (blend m p) ≤ supportValue p := by
  intro f
  apply supportValue_le
  intro a
  apply le_trans _ (m.const_value (supportValue p f)).le
  apply m.mono
  intro x
  change p.M (tr x (tr a f)) ≤ supportValue p f
  rw [tr_tr]
  exact le_supportValue _ _ _

/-- Zorn's lemma applied to the support functions of orbit hulls. The
limit of means along any descending chain supplies a lower bound. -/
theorem minimal_mean (S : Type*) [Monoid S] [TopologicalSpace S] [DiscreteTopology S] :
    ∃ p : Mean S, ∀ q : Mean S, supportValue p ≤ supportValue (blend q p) := by
  classical
  let m : Mean S := {
    M := (BoundedContinuousFunction.evalCLM ℝ (1 : S) (β := ℝ)).toLinearMap
    normed := rfl
    mono := fun _ _ h => h 1 }
  have h : ∃ v, Minimal (fun v => v ∈ Set.range (supportValue (S := S))) v := by
    apply zorn_ge₀
    intro C hC hc
    rcases C.eq_empty_or_nonempty with h0|h0
    · exact ⟨_,mem_range_self m,by simp [h0]⟩
    have : Nonempty C := h0.to_subtype
    have : IsCodirectedOrder C := ⟨directedOn_iff_directed.mp hc.directedOn⟩
    have hr (i : C) : ∃ q : Mean S, supportValue q = i.val := hC i.property
    choose q hq using hr
    let p := Ultrafilter.of (atBot : Filter C)
    obtain ⟨r,hl⟩ := ultralimit_means q p
    refine ⟨_,mem_range_self r,?_⟩
    intro v hv f
    apply supportValue_le
    intro a
    apply le_of_tendsto (hl _)
    have hle : ∀ᶠ i in p, i ≤ (⟨v,hv⟩ : C) :=
      (eventually_le_atBot _).filter_mono (Ultrafilter.of_le _)
    filter_upwards [hle] with i hi
    refine le_trans (le_supportValue (q i) f a) ?_
    rw [hq]
    exact hi f
  obtain ⟨v,⟨p,rfl⟩,hp⟩ := h
  exact ⟨p,fun q => hp (mem_range_self _) (blend_le q p)⟩

/-- A set on which the observable stays uniformly away from its supremum
has density zero. Averaging against a dominating mean would otherwise
strictly lower this one support value without raising any others. -/
theorem null_below [Countable S] (p : Mean S)
    (hp : ∀ q : Mean S, supportValue p ≤ supportValue (blend q p))
    (B : Set S) (f : S →ᵇ ℝ) (r : ℝ) (hr : r < supportValue p f)
    (hB : ∀ t ∈ B, p.M (tr t f) ≤ r) : dmp B = 0 := by
  obtain ⟨q,hq⟩ := dominating_mean B
  let v := supportValue p f
  have hv : v ≤ v - (v-r) * dmp B := by
    apply (hp q f).trans
    apply supportValue_le
    intro a
    let Z := BoundedContinuousFunction.const S v - (v-r) • tr a (ind B)
    have hle : (blend q p).M (tr a f) ≤ q.M Z := by
      apply q.mono
      intro x
      change p.M (tr x (tr a f)) ≤ v - (v-r) * tr a (ind B) x
      rw [tr_tr,tr_apply,ind_apply]
      by_cases h : a*x ∈ B
      · rw [indicator_of_mem h, Pi.one_apply,mul_one]
        linarith [hB _ h]
      · rw [indicator_of_notMem h,mul_zero,sub_zero]
        exact le_supportValue p f _
    refine hle.trans ?_
    unfold Z
    rw [map_sub,map_smul,q.const_value,smul_eq_mul]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hq a) (sub_nonneg.mpr hr.le)) v
  apply le_antisymm _ (dmp_nonneg B)
  exact le_of_mul_le_mul_left (by rw [mul_zero]; linarith) (sub_pos.mpr hr)

private theorem turn {c : ℕ → ℝ} (h0 : c 0 ≤ 0) (h1 : 0 < c 1) {M : ℝ}
    (hM : ∀ n, c n ≤ M) : ∃ n, c n + c (n+2) < 2 * c (n+1) := by
  by_contra! h
  have hi (n : ℕ) : c 1 ≤ c (n+1) - c n := by
    induction n with
    | zero => linarith
    | succ n ih => linarith [h n]
  have hg (n : ℕ) : (n+1 : ℕ) * c 1 ≤ c (n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast at *
      linarith [hi (n+1)]
  obtain ⟨n,hn⟩ := exists_nat_gt (M / c 1)
  have hgt := (div_lt_iff₀ h1).mp hn
  have hg' := hg n
  rw [Nat.cast_add,Nat.cast_one] at hg'
  linarith [hM (n+1)]

/-- A bounded nonconstant orbit has a translate that separates some
upper level set from itself. Apply discrete concavity to the maximal
increments of the orbit along powers of one monoid element. -/
theorem separated (p : Mean S) (a : S) (u : S →ᵇ ℝ) (hu : p.M (tr a u) < p.M u) :
    ∃ (f : S →ᵇ ℝ) (r : ℝ), r < supportValue p f ∧
      ∀ t : S, p.M (tr t f) + p.M (tr (a*t) f) ≤ 2*r := by
  let w (n : ℕ) := u - tr (a^n) u
  let c (n : ℕ) := supportValue p (w n)
  have he (n : ℕ) (x : S) :
      p.M (tr x (w n)) = p.M (tr x u) - p.M (tr (a^n*x) u) := by
    have hh : tr x (w n) = tr x u - tr x (tr (a^n) u) := rfl
    rw [hh,map_sub,tr_tr]
  have h0 : c 0 ≤ 0 := by
    apply supportValue_le
    intro x
    rw [he,pow_zero,one_mul,sub_self]
  have h1 : 0 < c 1 := by
    apply lt_of_lt_of_le _ (le_supportValue p _ 1)
    rw [he,pow_one,mul_one]
    have h : tr 1 u = u := by ext x; simp [tr_apply]
    rw [h]
    exact sub_pos.mpr hu
  have hM (n : ℕ) : c n ≤ ‖u‖ + ‖u‖ := by
    apply supportValue_le
    intro x
    rw [he]
    have hb (s : S) : |p.M (tr s u)| ≤ ‖u‖ :=
      (p.bound _).trans (u.norm_compContinuous_le _)
    linarith [(abs_le.mp (hb x)).2, (abs_le.mp (hb (a^n*x))).1]
  obtain ⟨n,hn⟩ := turn h0 h1 hM
  refine ⟨w (n+1),(c n + c (n+2))/2,?_,?_⟩
  · change _ < c (n+1)
    linarith
  · intro t
    have hL : p.M (tr (a*t) (w n)) ≤ c n := le_supportValue p _ _
    have hR : p.M (tr t (w (n+2))) ≤ c (n+2) := le_supportValue p _ _
    rw [he,← mul_assoc,← pow_succ] at hL
    rw [he] at hR
    rw [he,he,← mul_assoc,← pow_succ]
    linarith

variable [Countable S]

/-- A non-left-amenable monoid has a left two-syndetic null set whose
complement is null as well. No inverse of a is needed. -/
theorem two_syndetic_null (h : ¬Nonempty (LeftMean S)) :
    ∃ (a : S) (B : Set S), (univ : Set S) = B ∪ ((fun t => a*t) ⁻¹' B) ∧
      dmp B = 0 ∧ dmp Bᶜ = 0 := by
  classical
  obtain ⟨p,hp⟩ := minimal_mean S
  have hmove : ∃ (a : S) (u : S →ᵇ ℝ), p.M (tr a u) < p.M u := by
    by_contra! hn
    apply h
    refine ⟨⟨p,?_⟩⟩
    intro a u
    have hneg := hn a (-u)
    rw [show tr a (-u) = -tr a u from rfl,map_neg,map_neg,neg_le_neg_iff] at hneg
    exact le_antisymm hneg (hn a u)
  obtain ⟨a,u,hu⟩ := hmove
  obtain ⟨f,r,hr,hf⟩ := separated p a u hu
  let B := {t : S | p.M (tr t f) ≤ r}
  refine ⟨a,B,?_,null_below p hp B f r hr (fun _ ht => ht),?_⟩
  · apply Set.eq_of_subset_of_subset _ (subset_univ _)
    intro t _
    by_cases ht : p.M (tr t f) ≤ r
    · exact Or.inl ht
    · exact Or.inr (show p.M (tr (a*t) f) ≤ r by linarith [hf t])
  · apply null_below p hp Bᶜ (-f) (-r)
    · obtain ⟨_,⟨t,rfl⟩,ht⟩ := exists_lt_of_lt_csSup (range_nonempty _) hr
      apply lt_of_lt_of_le _ (le_supportValue p _ (a*t))
      rw [show tr (a*t) (-f) = -tr (a*t) f from rfl,map_neg]
      linarith [hf t]
    · intro t ht
      change ¬p.M (tr t f) ≤ r at ht
      rw [show tr t (-f) = -tr t f from rfl,map_neg]
      exact neg_le_neg (le_of_not_ge ht)

/-- Finite subadditivity characterizes left amenability. -/
theorem subadditive_iff (S : Type*) [Monoid S] [TopologicalSpace S]
    [DiscreteTopology S] [Countable S] :
    (∀ B D : Set S, dmp (B ∪ D) ≤ dmp B + dmp D) ↔ Nonempty (LeftMean S) := by
  refine ⟨?_,dmp_subadditive⟩
  intro h
  by_contra ha
  obtain ⟨_,B,_,hB,hC⟩ := two_syndetic_null ha
  have hh := h B Bᶜ
  rw [union_compl_self,dmp_univ,hB,hC] at hh
  linarith

/-- In the left amenable case any such cover forces mass at least one half. -/
theorem two_syndetic_lower (h : Nonempty (LeftMean S)) (B : Set S) (a b : S)
    (hc : (univ : Set S) = ((fun t => a*t) ⁻¹' B) ∪ ((fun t => b*t) ⁻¹' B)) :
    1/2 ≤ dmp B := by
  obtain ⟨m⟩ := h
  have hle : m.M 1 ≤ m.M (tr a (ind B) + tr b (ind B)) := by
    apply m.mono
    intro x
    have hx : a*x ∈ B ∨ b*x ∈ B := by
      have h' : x ∈ (univ : Set S) := trivial
      rwa [hc] at h'
    by_cases ha : a*x ∈ B <;> by_cases hb : b*x ∈ B <;>
      simp [ind_apply,tr_apply,ha,hb] at *
  rw [m.normed,map_add,m.left,m.left] at hle
  linarith [leftMean_le_dmp m B]

end Szemeredi.Amenable
