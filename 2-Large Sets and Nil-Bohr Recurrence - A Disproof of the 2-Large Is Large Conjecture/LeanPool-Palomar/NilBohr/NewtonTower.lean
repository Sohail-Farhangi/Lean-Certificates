module

public import NilBohr.NewtonLifts

/-!
# The Newton coordinate tower

The successive characters are taken in order of increasing superdiagonal,
and in decreasing order of differences on any one entry. Every coordinate
used in a cross term is therefore already integral. The resulting tower
has height at most the number of positions times the number of coefficients.
-/

@[expose] public section
noncomputable section
namespace NilBohr.PolyGroup

open Polynomial WeightedMatrices PolynomialRounding SizeFunction Finset Alweiss
open TopologicalSpace

variable {n V : ℕ} {a : Fin n → ℕ} {h : Monotone a}

def gap (e : Index n V) := e.2.1.val - e.1.val

/-- The remaining finite set has a coordinate of least gap, and of
largest order among the remaining coordinates of that gap. -/
theorem first_test (s : Finset (Index n V)) (hs : s.Nonempty) :
    ∃ e ∈ s, (∀ f ∈ s, gap e ≤ gap f) ∧
      ∀ f ∈ s, gap f = gap e → f.2.2.val ≤ e.2.2.val := by
  obtain ⟨u,hu,hmin⟩ := s.exists_min_image gap hs
  let S := s.filter fun f => gap f = gap u
  have hne : S.Nonempty := ⟨u, mem_filter.mpr ⟨hu, rfl⟩⟩
  obtain ⟨e,he,hmax⟩ := S.exists_max_image (fun f => f.2.2.val) hne
  obtain ⟨he,hgap⟩ := mem_filter.mp he
  exact ⟨e,he,fun f hf => hgap.trans_le (hmin f hf),
    fun f hf heq => hmax f (mem_filter.mpr ⟨hf,heq.trans hgap⟩)⟩

variable (L : Level h)

/-- Membership of a group element is specified by the coordinates that
have already been processed. -/
def Imposed (s : Finset (Index n V)) : Prop :=
  ∀ A : G h, A ∈ L.H ↔ ∀ f ∈ tests a V, f ∉ s → coord f A = 0

theorem lower_integral (hv : ∀ i, a i ≤ V)
    {s : Finset (Index n V)} (hs : Imposed L s) (A : G h) (ha : A ∈ L.H)
    (i j : Fin n) (hij : i < j) (hgap : ∀ f ∈ s, j.val - i.val < gap f) :
    ∀ z : ℤ, IsIntegralReal (val A z i j) := by
  apply integral_entry
  intro r hr
  have hrv : r ≤ V := hr.trans ((Nat.sub_le _ _).trans (hv j))
  let f : Index n V := (i,j,⟨r,Nat.lt_succ_of_le hrv⟩)
  exact (hs A).mp ha f (mem_filter.mpr ⟨mem_univ _,hij,hr⟩)
    (fun hmem => (lt_irrefl _ (hgap f hmem)))

/-- Select a character that can be added to the list of imposed conditions. -/
theorem choose_character (hv : ∀ i, a i ≤ V) {s : Finset (Index n V)}
    (hs : Imposed L s) (hsub : s ⊆ tests a V) (hne : s.Nonempty) :
    ∃ e ∈ s, ∃ P : L.Character, P.φ = coord e := by
  obtain ⟨e,he,hmin,hmax⟩ := first_test s hne
  have hit := hsub he
  have hij := (mem_filter.mp hit).2.1
  refine ⟨e,he,{
    φ := coord e
    cont := continuous_phase _ _ _
    mul := ?_
    fixed := ?_
    zero := fun A hA => phase_lattice A hA _ _ _
    lift := spike h e hit
    lift_cont := continuous_spike h e hit
    lift_mem := ?_
    lift_val := coord_spike h e hit
  },rfl⟩
  · intro A B hA hB
    have hval : e.1.val < e.2.1.val := hij
    apply phase_mul A B hij
    · intro k hik hkj
      apply lower_integral L hv hs A hA _ _ hik
      intro f hf
      apply lt_of_lt_of_le _ (hmin f hf)
      change e.1.val < k.val at hik
      change k.val < e.2.1.val at hkj
      unfold gap
      omega
    · intro k hik hkj
      apply lower_integral L hv hs B hB _ _ hkj
      intro f hf
      apply lt_of_lt_of_le _ (hmin f hf)
      change e.1.val < k.val at hik
      change k.val < e.2.1.val at hkj
      unfold gap
      omega
  · intro A hA
    unfold coord
    rw [phase_shift]
    suffices phase A e.1 e.2.1 (e.2.2.val + 1) = 0 by rw [this,zero_add]
    by_cases hh : e.2.2.val + 1 ≤ a e.2.1 - a e.1
    · have ht : e.2.2.val + 1 ≤ V := hh.trans ((Nat.sub_le _ _).trans (hv _))
      let f : Index n V := (e.1,e.2.1,⟨e.2.2.val + 1,Nat.lt_succ_of_le ht⟩)
      exact (hs A).mp hA f (mem_filter.mpr ⟨mem_univ _,hij,hh⟩) (fun hf =>
        Nat.not_succ_le_self _ (hmax f hf rfl))
    · exact phase_high _ _ _ _ (lt_of_not_ge hh)
  · intro x
    apply (hs _).mpr
    intro f hf hnf
    exact coord_spike_other h e hit x f hf (fun hfe => hnf (hfe.symm ▸ he))

theorem finished {V : ℕ} (hv : ∀ i, a i ≤ V) (hs : Imposed L (∅ : Finset (Index n V))) :
    ∀ A ∈ L.H, IntegerValued A.mat := by
  intro A hA z i j
  change IsIntegralReal (val A z i j)
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact lower_integral L hv hs A hA i j hij (by simp) z
  · rw [(unit_val _ _).2]
    exact ⟨1, Int.cast_one⟩
  · rw [(unit_val _ _).1 _ _ hji]
    exact IsIntegralReal.zero

/-- Process the remaining coordinates one at a time, preserving the
tower structure and increasing its height by one per new condition. -/
theorem finish_tower (hv : ∀ i, a i ≤ V) (s : Finset (Index n V))
    (hsub : s ⊆ tests a V) (hs : Imposed L s) {k : ℕ} (ht : CircleTower k L.Space L.action) :
    ∃ M : Level h, CircleTower (k + s.card) M.Space M.action ∧
      ∀ A ∈ M.H, IntegerValued A.mat := by
  induction s using Finset.strongInductionOn generalizing L k with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨L,ht,finished L hv hs⟩
    obtain ⟨e,he,P,hφ⟩ := choose_character L hv hs hsub hne
    have hs' : Imposed P.next (s.erase e) := by
      intro A
      change (A ∈ L.H ∧ P.φ A = 0) ↔ _
      rw [hs A,hφ]
      constructor
      · rintro ⟨ha,h0⟩ f hf hnf
        by_cases heq : f = e
        · exact heq.symm ▸ h0
        · exact ha f hf (fun hfs => hnf (mem_erase.mpr ⟨heq,hfs⟩))
      · intro ha
        exact ⟨fun f hf hnf => ha f hf (fun hfe => hnf (mem_of_mem_erase hfe)),
          ha e (hsub he) (notMem_erase _ _)⟩
    let : CompactSpace L.Space := L.compact
    let : T2Space L.Space := L.hausdorff
    have ht' := CircleTower.step P.step ht
    obtain ⟨M, hm, hint⟩ := ih (s.erase e) (erase_ssubset he) P.next
      ((erase_subset _ _).trans hsub) hs' ht'
    refine ⟨M,?_,hint⟩
    rw [show k + s.card = k + 1 + (s.erase e).card by
      have := card_erase_add_one he
      omega]
    exact hm

def initial (h : Monotone a) : Level h where
  H := ⊤
  closed := isClosed_univ
  stable := fun _ => iff_of_true trivial trivial
  lattice := fun _ _ => trivial

theorem initial_tower (h : Monotone a) :
    CircleTower 0 (initial h).Space (initial h).action := by
  let : Subsingleton (initial h).Space := ⟨by
    intro x y
    obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨B,rfl⟩ := QuotientGroup.mk_surjective y
    exact QuotientGroup.eq.mpr (Subgroup.mem_top _)⟩
  exact CircleTower.base _

theorem full_tower (h : Monotone a) (hv : ∀ i, a i ≤ V) :
    ∃ M : Level h, CircleTower (tests a V).card M.Space M.action ∧
      ∀ A ∈ M.H, IntegerValued A.mat := by
  have hs : Imposed (initial h) (tests a V) := fun _ =>
    ⟨fun _ _ he hne => False.elim (hne he),fun _ => trivial⟩
  simpa only [zero_add] using finish_tower (initial h) hv _ (Finset.Subset.refl _) hs (initial_tower h)

end NilBohr.PolyGroup
