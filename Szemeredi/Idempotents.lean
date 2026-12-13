module
public import Szemeredi.Systems
public import Szemeredi.Blocks
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology
namespace Szemeredi
attribute [local instance] Ultrafilter.mul

variable {X : Type*} [MeasurableSpace X] {G : Type*} [Group G] {k : ℕ}

section SecondMoment
variable {μ : Measure X} [IsProbabilityMeasure μ]

/-- The second moment of the counting function dominates the square of its mean. -/
theorem secondMoment {n : ℕ} (E : Fin n → Set X) (hm : ∀ i, MeasurableSet (E i))
    (d : ℝ) (hd : ∀ i, μ.real (E i) = d) :
    ((n : ℝ) * d)^2 ≤ ∑ i, ∑ j, μ.real (E i ∩ E j) := by
  let I (i : Fin n) := (E i).indicator (1 : X → ℝ)
  let J (i j : Fin n) := (E i ∩ E j).indicator (1 : X → ℝ)
  have hI (i : Fin n) : Integrable (I i) μ :=
    (integrable_const (1 : ℝ)).indicator (hm i)
  have hJ (i j : Fin n) : Integrable (J i j) μ :=
    (integrable_const (1 : ℝ)).indicator ((hm i).inter (hm j))
  have hprod (i j : Fin n) (x : X) : J i j x = I i x * I j x := by
    by_cases hi : x ∈ E i <;> by_cases hj : x ∈ E j <;>
      simp [I,J,hi,hj]
  let m : ℝ := n * d
  have hi : Integrable (fun x => ∑ i, I i x) μ :=
    integrable_finsetSum _ (fun i _ => hI i)
  have hj (i : Fin n) : Integrable (fun x => ∑ j, J i j x) μ :=
    integrable_finsetSum _ (fun j _ => hJ i j)
  have hb : (∫ x, 2 * m * (∑ i, I i x) - m^2 ∂μ) ≤ ∫ x, ∑ i, ∑ j, J i j x ∂μ := by
    apply integral_mono ((hi.const_mul _).sub (integrable_const _))
      (integrable_finsetSum _ (fun i _ => hj i))
    intro x
    have he : (∑ i, ∑ j, J i j x) = (∑ i, I i x)^2 := by
      rw [sq, Finset.sum_mul]
      simp only [Finset.mul_sum, hprod]
    change 2 * m * (∑ i, I i x) - m ^ 2 ≤ ∑ i, ∑ j, J i j x
    rw [he]
    nlinarith [sq_nonneg ((∑ i, I i x) - m)]
  have hIi : (∫ x, (∑ i, I i x) ∂μ) = m := by
    rw [integral_finsetSum _ (fun i _ => hI i)]
    simp [I, fun i => integral_indicator_one (μ := μ) (hm i), hd, m]
  have hJi : (∫ x, ∑ i, ∑ j, J i j x ∂μ) = ∑ i, ∑ j, μ.real (E i ∩ E j) := by
    rw [integral_finsetSum _ (fun i _ => hj i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hJ i j)]
    exact Finset.sum_congr rfl fun j _ => integral_indicator_one ((hm i).inter (hm j))
  rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul, hIi,
    integral_const, hJi] at hb
  change m ^ 2 ≤ _
  simpa only [probReal_univ, one_smul, show 2 * m * m - m^2 = m^2 by ring] using hb

/-- A finite family of translates of equal mass d has an off-diagonal
intersection of mass greater than b whenever n times the slack exceeds
the diagonal correction. -/
theorem largeIntersection {n : ℕ} (E : Fin n → Set X) (hm : ∀ i, MeasurableSet (E i))
    {d b : ℝ} (hd : ∀ i, μ.real (E i) = d) (hn : 0 < n)
    (h : d - b < n * (d ^ 2 - b)) :
    ∃ i j, i < j ∧ b < μ.real (E i ∩ E j) := by
  by_contra hbad
  have off (i j : Fin n) (hij : i < j) : μ.real (E i ∩ E j) ≤ b :=
    le_of_not_gt fun hgt => hbad ⟨i,j,hij,hgt⟩
  have bound (i j : Fin n) :
      μ.real (E i ∩ E j) ≤ b + (if i = j then d - b else 0) := by
    by_cases hij : i = j
    · subst j
      rw [inter_self,hd,ite_eq_left rfl]
      exact le_of_eq (by ring)
    rw [ite_eq_right hij, add_zero]
    rcases lt_or_gt_of_ne hij with h'|h'
    · exact off i j h'
    · rw [inter_comm]
      exact off j i h'
  have hle := (secondMoment E hm d hd).trans
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => bound i j)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hle
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  linarith [mul_lt_mul_of_pos_left h hn']

end SecondMoment

/-- Every finite-rank star set belongs to every idempotent. -/
theorem IPstar.mem_idempotent {r : ℕ} {D : Set G} (h : IPstar r D)
    (p : Ultrafilter G) (hp : p * p = p) : D ∈ p := by
  by_contra hn
  obtain ⟨a,ha⟩ := Hindman.exists_FP_of_large p hp Dᶜ (Ultrafilter.compl_mem_iff_notMem.mpr hn)
  obtain ⟨g,hg,hgD⟩ := h (firstTerms a r) (firstTerms_length a r)
  exact ha g (hindman_iff.mpr ⟨r,hg⟩) hgD

/-- Consecutive products of a list always lie in its finite-products set. -/
theorem consecutive_product (l : List G) (i j : ℕ) (hij : i < j) (hj : j ≤ l.length) :
    (l.take i).prod⁻¹ * (l.take j).prod ∈ FP l := by
  let t := (l.drop i).take (j - i)
  refine ⟨t,(List.take_sublist _ _).trans (List.drop_sublist _ _),?_,?_⟩
  · intro h
    have hh : t.length = j - i := by
      rw [show t = (l.drop i).take (j - i) from rfl, List.length_take, List.length_drop,
        min_eq_left (by omega)]
    rw [h, List.length_nil] at hh
    omega
  · have he : l.take j = l.take i ++ t := by
      change _ = l.take i ++ (l.drop i).take (j-i)
      rw [← List.take_add, Nat.add_sub_of_le hij.le]
    rw [he,List.prod_append,inv_mul_cancel_left]

theorem prefixMap_mul (j : Fin (k+1)) (a b : G) :
    prefixMap j (a * b) = prefixMap j a * prefixMap j b := by
  funext i
  simp only [prefixMap, Pi.mul_apply]
  split <;> simp

theorem prefixMap_one (j : Fin (k+1)) : prefixMap j (1 : G) = 1 := by
  ext
  simp [prefixMap]

namespace PSystem
variable (P : PSystem k G X) {A : Set X}

/-- The two-point correlation in a cumulative direction. -/
def pairCorr (A : Set X) (j : Fin (k+1)) (g : G) : ℝ :=
  P.μ.real (A ∩ P.T (prefixMap j g) ⁻¹' A)

/-- Finite-rank recurrence along any one cumulative direction. -/
theorem pair_IPstar (hA : MeasurableSet A) (j : Fin (k+1)) {r : ℕ} {b : ℝ}
    (h : P.μ.real A - b < ((r+1 : ℕ) : ℝ) * ((P.μ.real A) ^ 2 - b)) :
    IPstar r {g | b < P.pairCorr A j g} := by
  intro l hl
  let Q (i : Fin (r+1)) := (l.take i.val).prod
  let E (i : Fin (r+1)) := P.T (prefixMap j (Q i)⁻¹) ⁻¹' A
  have hm (i : Fin (r+1)) : MeasurableSet (E i) := (P.mp _).measurable hA
  have hd (i : Fin (r+1)) : P.μ.real (E i) = P.μ.real A :=
    (P.mp _).measureReal_preimage hA.nullMeasurableSet
  obtain ⟨i,t,hit,hgt⟩ := largeIntersection E hm hd (Nat.succ_pos _) h
  refine ⟨(Q i)⁻¹ * Q t,consecutive_product l i.val t.val hit (by omega),?_⟩
  have he : P.T (prefixMap j (Q t)) ⁻¹' (E i ∩ E t) =
      (A ∩ P.T (prefixMap j ((Q i)⁻¹ * Q t)) ⁻¹' A) := by
    ext x
    simp only [E,mem_preimage,mem_inter_iff,← P.mul,← prefixMap_mul,
      inv_mul_cancel,prefixMap_one,P.one]
    exact and_comm
  rw [← (P.mp (prefixMap j (Q t))).measureReal_preimage
    ((hm i).inter (hm t)).nullMeasurableSet,he] at hgt
  exact hgt

/-- In particular the explicit threshold in the one-action example works. -/
theorem pair_IPstar_half (hA : MeasurableSet A) (j : Fin (k+1)) {r : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hd : δ ≤ P.μ.real A) (hr : 2 / δ ≤ ((r+1 : ℕ) : ℝ)) :
    IPstar r {g | δ ^ 2 / 2 < P.pairCorr A j g} := by
  apply P.pair_IPstar hA j
  have hδd := hδ.trans_le hd
  have h1 := (div_le_iff₀ hδ).mp hr
  have hn : 0 ≤ ((r+1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hd hn)
  have h3 := mul_le_mul_of_nonneg_right h2 hδd.le
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hd 2) hn
  linarith [sq_pos_of_pos hδ]

/-- The p-limit of each two-point return correlation is at least μ(A)^2. -/
theorem pair_eventually (hA : MeasurableSet A) (j : Fin (k+1)) {b : ℝ}
    (hb : b < (P.μ.real A)^2) (p : Ultrafilter G) (hp : p * p = p) :
    ∀ᶠ g in p, b < P.pairCorr A j g := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((P.μ.real A - b) / ((P.μ.real A)^2 - b))
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
  have h := (div_lt_iff₀ (sub_pos.mpr hb)).mp (hn.trans_le hle)
  exact (P.pair_IPstar hA j h).mem_idempotent p hp

end PSystem

theorem prefixMap_zero (g : G) : prefixMap (0 : Fin (k+1)) g = 1 := by
  ext
  simp [prefixMap]

namespace PSystem
variable (P : PSystem k G X) {A : Set X}

theorem corner_subset_main (A : Set X) (g : G) : P.corner A g ⊆ A := by
  intro x hx
  simpa only [prefixMap_zero,P.one] using hx 0

/-- A single missed prefix suffices to prevent a corner. -/
theorem corr_loss (hA : MeasurableSet A) (g : G) :
    P.μ.real A - P.corr A g ≤
      ∑ j : Fin k, (P.μ.real A - P.pairCorr A j.succ g) := by
  let E (j : Fin k) := A ∩ P.T (prefixMap j.succ g) ⁻¹' A
  have hsub : A \ P.corner A g ⊆ ⋃ j : Fin k, A \ E j := by
    rintro x ⟨hx,hx'⟩
    by_contra hne
    apply hx'
    change ∀ j : Fin (k+1), P.T (prefixMap j g) x ∈ A
    rw [Fin.forall_fin_succ]
    refine ⟨by simpa only [prefixMap_zero,P.one] using hx, ?_⟩
    intro j
    by_contra h
    exact hne (mem_iUnion.mpr ⟨j,hx,fun hE => h hE.2⟩)
  rw [corr, ← measureReal_sdiff (P.corner_subset_main A g) (P.measurableSet_corner hA g)]
  apply (measureReal_mono hsub).trans
  apply (measureReal_iUnion_fintype_le (μ := P.μ) (fun j => A \ E j)).trans
  apply Finset.sum_le_sum
  intro j _
  rw [measureReal_sdiff (show E j ⊆ A from inter_subset_left)
    (hA.inter ((P.mp _).measurable hA))]
  exact le_rfl

/-- The ultrafilter limit exists for any bounded family of events. -/
theorem limit_event (E : G → Set X) (p : Ultrafilter G) :
    ∃ c : ℝ, Tendsto (fun g => P.μ.real (E g)) p (𝓝 c) := by
  let f (g : G) := P.μ.real (E g)
  have h : (↑(p.map f) : Filter ℝ) ≤ 𝓟 (Icc 0 1) := by
    rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
    exact Eventually.of_forall fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩
  obtain ⟨c,_,hc⟩ := isCompact_Icc.ultrafilter_le_nhds _ h
  rw [Ultrafilter.coe_map] at hc
  exact ⟨c,hc⟩

/-- Pair correlations have the sharp square lower bound along idempotents. -/
theorem pair_limit (hA : MeasurableSet A) (j : Fin (k+1))
    (p : Ultrafilter G) (hp : p * p = p) :
    ∃ c : ℝ, (P.μ.real A)^2 ≤ c ∧ c ≤ P.μ.real A ∧
      Tendsto (P.pairCorr A j) p (𝓝 c) := by
  obtain ⟨c,hc⟩ := P.limit_event (fun g => A ∩ P.T (prefixMap j g) ⁻¹' A) p
  change Tendsto (P.pairCorr A j) p (𝓝 c) at hc
  refine ⟨c,?_,le_of_tendsto hc (Eventually.of_forall fun _ => measureReal_mono
    inter_subset_left),hc⟩
  by_contra! hlt
  obtain ⟨b,hb,hb'⟩ := exists_between hlt
  obtain ⟨_,hs,ht⟩ := ((P.pair_eventually hA j hb' p hp).and
    ((tendsto_order.mp hc).2 b hb)).exists
  exact (lt_asymm hs ht)

/-- A quantitative lower bound valid for all k. It is positive at high density,
and at k = 1 reduces to the sharp lower bound for all densities. -/
theorem idempotent_bound (hA : MeasurableSet A) (p : Ultrafilter G) (hp : p * p = p) :
    ∃ c : ℝ, P.μ.real A - k * (P.μ.real A - (P.μ.real A)^2) ≤ c ∧
      Tendsto (P.corr A) p (𝓝 c) := by
  obtain ⟨c,hc⟩ := P.limit_event (P.corner A) p
  change Tendsto (P.corr A) p (𝓝 c) at hc
  choose b hb _hu ht using fun j : Fin k => P.pair_limit hA j.succ p hp
  let d := P.μ.real A
  have hsum : Tendsto (fun g => ∑ j : Fin k, (d - P.pairCorr A j.succ g)) p
      (𝓝 (∑ j, (d - b j))) :=
    tendsto_finsetSum _ fun j _ => tendsto_const_nhds.sub (ht j)
  have hle : d - c ≤ ∑ j, (d - b j) :=
    le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub hc) hsum (P.corr_loss hA)
  have hbound : (∑ j, (d - b j)) ≤ ∑ _ : Fin k, (d - d^2) :=
    Finset.sum_le_sum fun j _ => sub_le_sub_left (hb j) d
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hbound
  refine ⟨c,?_,hc⟩
  change d - k * (d - d^2) ≤ c
  linarith

theorem idempotent_high_density (hA : MeasurableSet A) (hpos : 0 < P.μ.real A)
    (hd : k * (1 - P.μ.real A) < 1) (p : Ultrafilter G) (hp : p * p = p) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (P.corr A) p (𝓝 c) := by
  obtain ⟨c,hc,ht⟩ := P.idempotent_bound hA p hp
  exact ⟨c, (show 0 < P.μ.real A - k * (P.μ.real A - (P.μ.real A)^2) by
    linarith [mul_lt_mul_of_pos_left hd hpos]).trans_le hc, ht⟩

end PSystem

/-- The shift on the universal symbolic model as a joint action. -/
def symbolicSystem {μ : ProbabilityMeasure (ShiftSpace k)} (hi : ShiftInvariant μ) :
    PSystem k Gamma (ShiftSpace k) where
  μ := μ
  prob := inferInstance
  T := symShift
  one x := by funext a; simp [symShift]
  mul a b x := by funext t; simp [symShift,mul_assoc]
  mp := hi

theorem symbolic_corner {μ : ProbabilityMeasure (ShiftSpace k)} (hi : ShiftInvariant μ)
    (g : Gamma) : (symbolicSystem hi).corner (mainEvent k) g = cornerEvent k g := by
  ext x
  simp [symbolicSystem, PSystem.corner,cornerEvent,mainEvent,symShift]

/-- Proposition 3.1 for one action, without any restriction on the measure. -/
theorem idempotentRecurrence_one : IdempotentRecurrence 1 := by
  intro μ hi hm p hp
  have hd : (1 : ℕ) * (1 - (μ : Measure _).real (mainEvent 1)) < (1 : ℝ) := by
    rw [Nat.cast_one, one_mul]
    exact sub_lt_self _ hm
  obtain ⟨c,hc,ht⟩ := (symbolicSystem hi).idempotent_high_density
    (isClopen_mainEvent 1).isClosed.measurableSet hm hd p hp
  refine ⟨c,hc,?_⟩
  have he : (symbolicSystem hi).corr (mainEvent 1) =
      fun g => (μ : Measure _).real (cornerEvent 1 g) := by
    funext g
    rw [PSystem.corr,symbolic_corner]
    rfl
  rw [he] at ht
  exact ht


namespace PSystem
variable (P : PSystem k G X) {A : Set X}

/-- Finite approximation of an orbit in distance given by measure of symmetric
difference. Only the event under consideration needs to have this property. -/
def CompactAt (A : Set X) (j : Fin (k+1)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ F : Finset (Set X), ∀ g : G, ∃ B ∈ F,
    P.μ.real (B \ P.T (prefixMap j g) ⁻¹' A) +
      P.μ.real ((P.T (prefixMap j g) ⁻¹' A) \ B) < ε

theorem compactAt_of_finite_range {j : Fin (k+1)}
    (h : (Set.range (fun g => P.T (prefixMap j g) ⁻¹' A)).Finite) :
    P.CompactAt A j := by
  classical
  intro ε hε
  refine ⟨h.toFinset,fun g => ⟨P.T (prefixMap j g) ⁻¹' A,?_,?_⟩⟩
  · exact h.mem_toFinset.mpr ⟨g,rfl⟩
  · simpa only [sdiff_self, measureReal_empty, add_zero] using hε

/-- Only the preimage of the event is needed in the compact case. A single
ball around a fixed centre contains p-almost every translate. Idempotence
then puts both t and gt in this same ball for p-almost all g and t. -/
theorem compact_loss {j : Fin (k+1)} (hA : MeasurableSet A) (hc : P.CompactAt A j)
    (p : Ultrafilter G) (hp : p * p = p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in p, P.μ.real A - P.pairCorr A j g < ε := by
  obtain ⟨F, hF⟩ := hc (ε/2) (half_pos hε)
  let E (g : G) := P.T (prefixMap j g) ⁻¹' A
  let close (B : Set X) (g : G) :=
    P.μ.real (B \ E g) + P.μ.real (E g \ B) < ε/2
  obtain ⟨B,_,hB⟩ := (Ultrafilter.eventually_exists_mem_iff
    (f := p) (P := close) F.finite_toSet).mp (Eventually.of_forall hF)
  have hmix : ∀ᶠ g in p, ∀ᶠ t in p, close B (g*t) :=
    (Ultrafilter.eventually_mul p p (close B)).mp (hp.symm ▸ hB)
  filter_upwards [hmix] with g hg
  obtain ⟨t,ht,hgt⟩ := (hB.and hg).exists
  have incl : E t \ E (g*t) ⊆ (E t \ B) ∪ (B \ E (g*t)) := by
    intro x hx
    by_cases hxB : x ∈ B
    · exact Or.inr ⟨hxB,hx.2⟩
    · exact Or.inl ⟨hx.1,hxB⟩
  have hle := (measureReal_mono (μ := P.μ) incl).trans (measureReal_union_le _ _)
  have hpair : P.μ.real (E t \ E (g*t)) < ε := by
    change P.μ.real (B \ E t) + P.μ.real (E t \ B) < ε/2 at ht
    change P.μ.real (B \ E (g*t)) + P.μ.real (E (g*t) \ B) < ε/2 at hgt
    linarith [measureReal_nonneg (μ := P.μ) (s := B \ E t),
      measureReal_nonneg (μ := P.μ) (s := E (g*t) \ B)]
  have he : P.T (prefixMap j t) ⁻¹' (A \ (A ∩ E g)) = E t \ E (g*t) := by
    ext x
    simp only [E, mem_preimage,Set.mem_sdiff,mem_inter_iff,prefixMap_mul,P.mul]
    tauto
  rw [← he, (P.mp _).measureReal_preimage
    (hA.diff (hA.inter ((P.mp _).measurable hA))).nullMeasurableSet,
    measureReal_sdiff inter_subset_left (hA.inter ((P.mp _).measurable hA))] at hpair
  exact hpair

/-- For precompact orbits the idempotent limit is maximal. -/
theorem compact_pair_limit {j : Fin (k+1)} (hA : MeasurableSet A) (hc : P.CompactAt A j)
    (p : Ultrafilter G) (hp : p * p = p) :
    Tendsto (P.pairCorr A j) p (𝓝 (P.μ.real A)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [P.compact_loss hA hc p hp (sub_pos.mpr hb)] with g hg
    linarith
  · intro b hb
    exact Eventually.of_forall fun g =>
      lt_of_le_of_lt (measureReal_mono inter_subset_left) hb

/-- Compact prefixes do not contribute to the loss term. In particular,
one unrestricted direction and any number of compact directions still give
the sharp two-point bound. -/
theorem idempotent_bound_except (hA : MeasurableSet A)
    (F : Finset (Fin k)) (hF : ∀ j ∉ F, P.CompactAt A j.succ)
    (p : Ultrafilter G) (hp : p * p = p) :
    ∃ c : ℝ, P.μ.real A - F.card * (P.μ.real A - (P.μ.real A)^2) ≤ c ∧
      Tendsto (P.corr A) p (𝓝 c) := by
  obtain ⟨c,hc⟩ := P.limit_event (P.corner A) p
  change Tendsto (P.corr A) p (𝓝 c) at hc
  choose b hb _hu ht using fun j : Fin k => P.pair_limit hA j.succ p hp
  let d := P.μ.real A
  have hsum : Tendsto (fun g => ∑ j : Fin k, (d - P.pairCorr A j.succ g)) p
      (𝓝 (∑ j, (d - b j))) :=
    tendsto_finsetSum _ fun j _ => tendsto_const_nhds.sub (ht j)
  have hle : d - c ≤ ∑ j, (d - b j) :=
    le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub hc) hsum (P.corr_loss hA)
  have hbound : (∑ j, (d - b j)) ≤ ∑ j : Fin k, (if j ∈ F then d - d^2 else 0) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j ∈ F
    · rw [ite_eq_left hj]
      exact sub_le_sub_left (hb j) d
    rw [ite_eq_right hj, tendsto_nhds_unique (ht j) (P.compact_pair_limit hA (hF j hj) p hp)]
    exact le_of_eq (sub_self _)
  have hf : Finset.univ.filter (fun j => j ∈ F) = F := by ext; simp
  rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul] at hbound
  exact ⟨c,by change d - F.card * (d - d^2) ≤ c; linarith,hc⟩

theorem idempotent_compact (hA : MeasurableSet A)
    (h : ∀ j : Fin k, P.CompactAt A j.succ) (p : Ultrafilter G) (hp : p * p = p) :
    Tendsto (P.corr A) p (𝓝 (P.μ.real A)) := by
  obtain ⟨c,hc,ht⟩ := P.idempotent_bound_except hA ∅ (fun j _ => h j) p hp
  have hle : c ≤ P.μ.real A := le_of_tendsto ht
    (Eventually.of_forall fun g => measureReal_mono (P.corner_subset_main A g))
  have he : c = P.μ.real A := le_antisymm hle (by simpa using hc)
  exact he ▸ ht

end PSystem

end Szemeredi
