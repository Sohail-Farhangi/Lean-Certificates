module

public import NilBohr.FactorArgument

/-!
# The diagonal orbit formulation of the linear characteristic factor input

Theorem A of Glasner, Huang, Shao, Weiss and Ye (arXiv:2006.12385)
uses an almost one-to-one diagram and saturation of the two-sided orbit
closure of generic diagonal points. Here we prove that this formulation
implies the open-set lifting property used in the argument for Theorem 4.3.
The existence of such a diagram with saturated orbits is an external input.

Time in the saturation hypothesis runs in both directions. The witness
in the conclusion is a natural number. The conversion uses syndeticity
of ordinary multiple returns in the compact minimal system.
-/

@[expose] public section
namespace NilBohr

open Function Set

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The two-sided orbit of a diagonal point under T × T² × ... × Tᵐ. -/
def diagonalOrbit (T : X ≃ₜ X) (m : ℕ) (x : X) : Set (Fin m → X) :=
  range (fun t : ℕ => fun j : Fin m => T^[(j.val + 1) * t] x) ∪
    range (fun t : ℕ => fun j : Fin m => T.symm^[(j.val + 1) * t] x)

/-- For each dimension at least two, a dense set of diagonal points
has saturated two-sided orbit closure. The stronger dense Gδ statement
is unnecessary for this implication. -/
def DiagonalSaturation (T : X ≃ₜ X) (π : X → Y) : Prop :=
  ∀ m : ℕ, 2 ≤ m → Dense {x : X |
    ∀ z ∈ closure (diagonalOrbit T m x), ∀ w : Fin m → X,
      (∀ j, π (w j) = π (z j)) → w ∈ closure (diagonalOrbit T m x)}

namespace DiagonalSaturation

/-- A backwards-time configuration yields a forward-time configuration in
the same family of open sets, without reversing their order. -/
theorem forward_of_backward [CompactSpace X] (T : X ≃ₜ X) (hm : ForwardMinimal T)
    {ι : Type} [Fintype ι] (p : ι → ℕ) (V : ι → Set X) (ho : ∀ i, IsOpen (V i))
    (t : ℕ) (x : X) (hx : ∀ i, T.symm^[p i * t] x ∈ V i) :
    ∃ s : ℕ, ∃ y : X, ∀ i, T^[p i * s] y ∈ V i := by
  let W := ⋂ i, (T.symm : X → X)^[p i * t] ⁻¹' V i
  have hW : IsOpen W :=
    isOpen_iInter_of_finite fun i => (ho i).preimage (T.symm.continuous.iterate _)
  obtain ⟨b, hb⟩ := syndetic_multipleReturns T hm W hW ⟨x, mem_iInter.mpr hx⟩
    (Finset.univ.sup p)
  obtain ⟨j, _, _, y, hy⟩ := hb (t + 1) (Nat.succ_pos t)
  refine ⟨1 + j, y, ?_⟩
  intro i
  have h : T.symm^[p i*t] (T^[p i * (t + 1 + j)] y) ∈ V i :=
    mem_iInter.mp (hy (p i) (Finset.le_sup (f := p) (Finset.mem_univ i))) i
  have hleft : LeftInverse (T.symm : X → X) T := T.symm_apply_apply
  rwa [Nat.add_assoc t 1 j, Nat.mul_add, iterate_add_apply,
    hleft.iterate (p i*t) _] at h

/-- Use a translate of the diagonal slopes to include slope zero. The
fixed coordinates of the ambient product may be left unconstrained. -/
theorem linearLifting [CompactSpace X] (T : X ≃ₜ X) (π : X → Y)
    (hc : Continuous π) (hs : Surjective π) (hm : ForwardMinimal T)
    (h : DiagonalSaturation T π) : LinearLifting T π := by
  classical
  intro ι _ p hp V ho hcommon
  obtain ⟨y, hy⟩ := hcommon
  let m := Finset.univ.sup p + 2
  let iota : ι → Fin m := fun i =>
    ⟨p i, by have hi := Finset.le_sup (f := p) (Finset.mem_univ i); unfold m; omega⟩
  have hiota : Injective iota := fun _ _ hij => hp (congrArg Fin.val hij)
  let W := ⋂ i, π ⁻¹' interior (π '' V i)
  have hW : IsOpen W :=
    isOpen_iInter_of_finite fun _ => isOpen_interior.preimage hc
  obtain ⟨x₀, rfl⟩ := hs y
  obtain ⟨x, hsat, hx⟩ := (h m (by unfold m; omega)).exists_mem_open hW
    ⟨x₀, mem_iInter.mpr hy⟩
  have hlift (i : ι) : ∃ z ∈ V i, π z = π x :=
    interior_subset (show π x ∈ interior (π '' V i) from mem_iInter.mp hx i)
  choose z hz hz' using hlift
  let w : Fin m → X := extend iota z (fun _ => x)
  have hw (i : ι) : w (iota i) = z i := hiota.extend_apply z _ i
  have hsame (j : Fin m) : π (w j) = π x := by
    by_cases hj : ∃ i, iota i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [hw, hz']
    · exact congrArg π (extend_apply' z (fun _ => x) j hj)
  have hdiagonal : (fun _ : Fin m => x) ∈ closure (diagonalOrbit T m x) := by
    apply subset_closure
    exact Or.inl ⟨0, by funext j; simp⟩
  have hcl := hsat _ hdiagonal w hsame
  let C := ⋂ i, (fun v : Fin m → X => v (iota i)) ⁻¹' V i
  have hC : IsOpen C :=
    isOpen_iInter_of_finite fun i => (ho i).preimage (continuous_apply _)
  have hwC : w ∈ C := by
    apply mem_iInter.mpr
    intro i
    change w (iota i) ∈ V i
    rw [hw]
    exact hz i
  obtain ⟨v, hv, hv'⟩ := mem_closure_iff.mp hcl C hC hwC
  rcases hv' with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · refine ⟨t, T^[t] x, ?_⟩
    intro i
    have hh : T^[(p i + 1) * t] x ∈ V i := mem_iInter.mp hv i
    rwa [Nat.succ_mul, iterate_add_apply] at hh
  · apply forward_of_backward T hm p V ho t (T.symm^[t] x)
    intro i
    have hh : T.symm^[(p i + 1) * t] x ∈ V i := mem_iInter.mp hv i
    rwa [Nat.succ_mul, iterate_add_apply] at hh

end DiagonalSaturation

open ProLimits TopologicalSpace

/-- The part of the almost one-to-one diagram needed for linear lifting.
The upper factor is open. The lower horizontal map has singleton fibers
at a dense set of points. No one-to-one property of σ is needed. -/
structure SaturatedDiagram (T : X ≃ₜ X) (π : X → Y) where
  A : Type
  [topA : TopologicalSpace A]
  [compactA : CompactSpace A]
  B : Type
  [topB : TopologicalSpace B]
  TA : A ≃ₜ A
  minimal : ForwardMinimal TA
  σ : A → X
  σCont : Continuous σ
  σOnto : Surjective σ
  σComm : Semiconj σ TA T
  τ : B → Y
  single : Dense {y : Y | ∃ z : B, τ z = y ∧ ∀ z' : B, τ z' = y → z' = z}
  ρ : A → B
  ρCont : Continuous ρ
  ρOnto : Surjective ρ
  ρOpen : IsOpenMap ρ
  comm : ∀ a, τ (ρ a) = π (σ a)
  sat : DiagonalSaturation TA ρ

attribute [instance] SaturatedDiagram.topA SaturatedDiagram.topB SaturatedDiagram.compactA

/-- Pull back the test sets along σ, choose a common singleton fiber,
apply saturation on the open extension, and project the visits back. -/
theorem SaturatedDiagram.linearLifting {T : X ≃ₜ X} {π : X → Y}
    (D : SaturatedDiagram T π) : LinearLifting T π := by
  intro ι _ p hp V ho hcommon
  obtain ⟨y, hy⟩ := hcommon
  let W := ⋂ i, interior (π '' V i)
  have hW : IsOpen W := isOpen_iInter_of_finite fun _ => isOpen_interior
  obtain ⟨y', ⟨z, _, hunique⟩, hy'⟩ :=
    D.single.exists_mem_open hW ⟨y, mem_iInter.mpr hy⟩
  let U (i : ι) := D.σ ⁻¹' V i
  have hU (i : ι) : IsOpen (U i) := (ho i).preimage D.σCont
  have hz (i : ι) : z ∈ interior (D.ρ '' U i) := by
    rw [(D.ρOpen _ (hU i)).interior_eq]
    obtain ⟨x, hx, hxy⟩ := interior_subset (show y' ∈ interior (π '' V i) from
      mem_iInter.mp hy' i)
    obtain ⟨a, rfl⟩ := D.σOnto x
    exact ⟨a, hx, hunique _ ((D.comm a).trans hxy)⟩
  obtain ⟨t, a, ha⟩ := D.sat.linearLifting D.TA D.ρ D.ρCont D.ρOnto D.minimal
    ι p hp U hU ⟨z, hz⟩
  refine ⟨t, D.σ a, fun i => ?_⟩
  rw [← D.σComm.iterate_right (p i * t) a]
  exact ha i

/-- Diagram existence for the maximal pro-factor of a given class.
The use of this condition for nilsystems isolates the outside input of
Glasner, Huang, Shao, Weiss and Ye, Theorem A with its open diagram. -/
def HasSaturatedDiagrams (K : SystemClass) : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [MetrizableSpace X] [MetrizableSpace Y]
    [Nonempty X] (T : X ≃ₜ X) (R : Y ≃ₜ Y) (π : X → Y), ForwardMinimal T →
    MaximalProFactor K T R π → Nonempty (SaturatedDiagram T π)

/-- The qualitative factor property used in Theorem 4.3 follows
from the diagonal orbit version of the characteristic factor theorem. -/
theorem HasSaturatedDiagrams.characteristic {K : SystemClass} (h : HasSaturatedDiagrams K) :
    Characteristic K := by
  intro X Y _ _ _ _ _ _ _ T R π hT hπ
  obtain ⟨D⟩ := h X Y T R π hT hπ
  exact D.linearLifting

end NilBohr
