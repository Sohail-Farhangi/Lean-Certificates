module

public import NilBohr.ClopenDefinitions
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Recurrence along a tower of compact metrizable systems

The inverse-limit argument of Proposition 4.2 is independent of the choice
of the finite-stage class. A presentation identifies the given system with
all compatible sequences of points in a countable tower. Each coordinate
projection is proved to be onto. Compactness gives a cylinder inside any
open neighborhood by considering the points outside the neighborhood.

The two characterizations at finite stages are separate hypotheses in the
last theorem. The transfer of either recurrence property to and from the
inverse limit requires no such hypothesis.
-/

@[expose] public section

namespace NilBohr.ProLimits

open TopologicalSpace

/-- A class of dynamical systems, with its topology and action specified. -/
abbrev SystemClass := ∀ (X : Type) [TopologicalSpace X], (X ≃ₜ X) → Prop

/-- A compact metrizable system at one level of a tower. -/
structure Stage where
  X : Type
  [top : TopologicalSpace X]
  [compact : CompactSpace X]
  [metric : MetrizableSpace X]
  T : X ≃ₜ X

attribute [instance] Stage.top Stage.compact Stage.metric

/-- A realization of the inverse limit. The last two fields express bijectivity
onto the subspace of compatible sequences. The coordinate maps are continuous,
so for compact X the induced bijection to this Hausdorff space is a homeomorphism. -/
structure Presentation (K : SystemClass) {X : Type} [TopologicalSpace X] (T : X ≃ₜ X) where
  stage : ℕ → Stage
  belongs : ∀ i, K (stage i).X (stage i).T
  bond : ∀ i, (stage (i+1)).X → (stage i).X
  bondCont : ∀ i, Continuous (bond i)
  bondOnto : ∀ i, Function.Surjective (bond i)
  bondComm : ∀ i, Function.Semiconj (bond i) (stage (i+1)).T (stage i).T
  p : ∀ i, X → (stage i).X
  cont : ∀ i, Continuous (p i)
  comm : ∀ i, Function.Semiconj (p i) T (stage i).T
  compat : ∀ i x, bond i (p (i+1) x) = p i x
  separate : ∀ x y, (∀ i, p i x = p i y) → x = y
  realize : ∀ z : ∀ i, (stage i).X, (∀ i, bond i (z (i+1)) = z i) →
    ∃ x, ∀ i, p i x = z i

/-- Inverse limits of systems from K, allowing topological conjugacy. -/
def IsPro (K : SystemClass) : SystemClass := fun _ _ T => Nonempty (Presentation K T)

/-- Pointwise recurrence in every nonempty minimal member of the class. -/
def Pointwise (K : SystemClass) (S : Set ℕ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [Nonempty X] (T : X ≃ₜ X), K X T → ForwardMinimal T →
    ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U → ∃ d ∈ S, 0 < d ∧ T^[d] x ∈ U

/-- Multiple topological recurrence in every nonempty minimal member of the class. -/
def Multiple (K : SystemClass) (S : Set ℕ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [Nonempty X] (T : X ≃ₜ X), K X T → ForwardMinimal T →
    ∀ U : Set X, IsOpen U → U.Nonempty → ∀ ℓ : ℕ, 0 < ℓ →
      (S ∩ multipleReturns T U ℓ).Nonempty

variable {K : SystemClass} {S : Set ℕ} {X : Type} [TopologicalSpace X] {T : X ≃ₜ X}

/-- A constant tower presents each original system as an inverse limit. -/
theorem isPro_of_mem [CompactSpace X] [MetrizableSpace X] (hT : K X T) :
    IsPro K X T := by
  refine ⟨{
    stage := fun _ => { X := X, T := T }
    belongs := fun _ => hT
    bond := fun _ => id
    bondCont := fun _ => continuous_id
    bondOnto := fun _ => Function.surjective_id
    bondComm := fun _ _ => rfl
    p := fun _ => id
    cont := fun _ => continuous_id
    comm := fun _ _ => rfl
    compat := fun _ _ => rfl
    separate := fun _ _ h => h 0
    realize := ?_
  }⟩
  intro z hz
  refine ⟨z 0, fun i => ?_⟩
  induction i with
  | zero => rfl
  | succ i ih => exact ih.trans (hz i).symm

namespace Presentation

variable (P : Presentation K T)

/-- A prescribed coordinate extends downwards by the bonding maps and
upwards by choosing a right inverse of each surjection. -/
theorem onto (n : ℕ) : Function.Surjective (P.p n) := by
  intro y
  choose next hnext using P.bondOnto
  let down : ∀ i, i ≤ n → (P.stage i).X := fun _ h =>
    Nat.decreasingInduction (motive := fun i _ => (P.stage i).X)
      (fun k _ => P.bond k) y h
  let up : ∀ i, n ≤ i → (P.stage i).X := fun _ h =>
    Nat.leRec (motive := fun i _ => (P.stage i).X) y (fun k _ => next k) h
  let z : ∀ i, (P.stage i).X := fun i => if h : i ≤ n then down i h else up i (by omega)
  have lo (i : ℕ) (h : i ≤ n) : z i = down i h := dite_eq_left h
  have hi (i : ℕ) (h : n ≤ i) : z i = up i h := by
    rcases h.eq_or_lt with rfl | hlt
    · rw [lo _ le_rfl]
      simp [down, up]
    · exact dite_eq_right (by omega)
  have hz : ∀ i, P.bond i (z (i+1)) = z i := by
    intro i
    by_cases h : i < n
    · rw [lo _ h, lo _ h.le]
      exact (Nat.decreasingInduction_succ_left (motive := fun i _ => (P.stage i).X)
        (fun k _ => P.bond k) y h h.le).symm
    · have hn : n ≤ i := by omega
      rw [hi _ (by omega), hi _ hn]
      dsimp only [up]
      rw [Nat.leRec_succ _ _ hn, hnext]
  obtain ⟨x, hx⟩ := P.realize z hz
  refine ⟨x, ?_⟩
  rw [hx, lo _ le_rfl]
  simp [down]

/-- Minimality passes to each level of the inverse limit. -/
theorem minimal (hT : ForwardMinimal T) (i : ℕ) : ForwardMinimal (P.stage i).T := by
  intro y V hV hne
  obtain ⟨x, rfl⟩ := P.onto i y
  obtain ⟨v, hv⟩ := hne
  obtain ⟨z, rfl⟩ := P.onto i v
  obtain ⟨n, hn, hx⟩ := hT x (P.p i ⁻¹' V) (hV.preimage (P.cont i)) ⟨z, hv⟩
  refine ⟨n, hn, ?_⟩
  rw [← (P.comm i).iterate_right n x]
  exact hx

/-- In a compact limit, every neighborhood contains a one-coordinate
cylinder about its specified point. No projection of an arbitrary open
set is asserted to be open. -/
theorem cylinder [CompactSpace X] (x : X) (U : Set X) (hU : IsOpen U) (hx : x ∈ U) :
    ∃ i, ∃ V : Set (P.stage i).X, IsOpen V ∧ P.p i x ∈ V ∧ P.p i ⁻¹' V ⊆ U := by
  let W : ℕ → Set X := fun i => {y | P.p i y ≠ P.p i x}
  have hopen (i : ℕ) : IsOpen (W i) :=
    (isClosed_eq (P.cont i) continuous_const).isOpen_compl
  have hcov : Uᶜ ⊆ ⋃ i, W i := by
    intro y hy
    by_contra h
    have he : y = x := P.separate y x (fun i => by
      by_contra hne
      exact h (Set.mem_iUnion.mpr ⟨i, hne⟩))
    exact hy (he.symm ▸ hx)
  have hmono : Monotone W := by
    apply monotone_nat_of_le_succ
    intro i y hy h
    apply hy
    rw [← P.compat i y, ← P.compat i x, show P.p (i+1) y = P.p (i+1) x from h]
  obtain ⟨i, hi⟩ := hU.isClosed_compl.isCompact.elim_directed_cover W hopen hcov
    hmono.directed_le
  refine ⟨i, (P.p i '' Uᶜ)ᶜ,
    (hU.isClosed_compl.isCompact.image (P.cont i)).isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨y, hy, heq⟩
    exact hi hy heq
  · intro y hy
    by_contra hn
    exact hy ⟨y, hn, rfl⟩

end Presentation

/-- Pointwise recurrence is unchanged by passing to inverse limits. -/
theorem pointwise_iff : Pointwise (IsPro K) S ↔ Pointwise K S := by
  constructor
  · intro h X _ _ _ _ T hT
    exact h X T (isPro_of_mem hT)
  · intro h X _ _ _ _ T hP hT x U hU hx
    obtain ⟨P⟩ := hP
    obtain ⟨i, V, hV, hv, hsub⟩ := P.cylinder x U hU hx
    let : Nonempty (P.stage i).X := ⟨P.p i x⟩
    obtain ⟨d, hd, hpos, hreturn⟩ := h _ (P.stage i).T (P.belongs i)
      (P.minimal hT i) (P.p i x) V hV hv
    refine ⟨d, hd, hpos, hsub ?_⟩
    rw [Set.mem_preimage, (P.comm i).iterate_right d x]
    exact hreturn

/-- Multiple recurrence is unchanged by passing to inverse limits. -/
theorem multiple_iff : Multiple (IsPro K) S ↔ Multiple K S := by
  constructor
  · intro h X _ _ _ _ T hT
    exact h X T (isPro_of_mem hT)
  · intro h X _ _ _ _ T hP hT U hU hne ℓ hℓ
    obtain ⟨P⟩ := hP
    obtain ⟨x, hx⟩ := hne
    obtain ⟨i, V, hV, hv, hsub⟩ := P.cylinder x U hU hx
    let : Nonempty (P.stage i).X := ⟨P.p i x⟩
    obtain ⟨d, hd, hpos, y, hy⟩ := h _ (P.stage i).T (P.belongs i)
      (P.minimal hT i) V hV ⟨_, hv⟩ ℓ hℓ
    obtain ⟨z, rfl⟩ := P.onto i y
    refine ⟨d, hd, hpos, z, fun j hj => hsub ?_⟩
    rw [Set.mem_preimage, (P.comm i).iterate_right (j*d) z]
    exact hy j hj

/-- Proposition 4.2, with the two external finite-stage characterizations
exhibited as hypotheses for the selected class K. -/
theorem proposition_4_2 (hpoint : NilBohrRecurrent S ↔ Pointwise K S)
    (hmultiple : Pointwise K S ↔ Multiple K S) :
    (NilBohrRecurrent S ↔ Pointwise (IsPro K) S) ∧
    (Pointwise (IsPro K) S ↔ Multiple (IsPro K) S) :=
  ⟨hpoint.trans pointwise_iff.symm, pointwise_iff.trans (hmultiple.trans multiple_iff.symm)⟩

end NilBohr.ProLimits
