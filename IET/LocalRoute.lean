module

public import IET.LocalPlan
public import IET.ExtractionModuloAny

/-! # The exact layer actions on an arbitrary marked path segment -/

@[expose] public section
noncomputable section
namespace IET.Extraction

open Filter MeasureTheory Module IET.Flags IET.Slide IET.Vertex IET.Coefficient
open scoped Matrix Classical

variable {X G K ι : Type*} [MeasurableSpace X] [Field K] [Fintype ι]
  [AddCommGroup G] [Algebra (Laurent G) K] [IsFractionRing (Laurent G) K]

local notation "φ" => algebraMap (Laurent G) K

namespace Reverse

variable [DecidableEq ι]

structure Route (a b : Tab ι G) (s : K ≃+* K) (R : (ι → K) → (ι → K)) where
  w : ι → List ι
  m : Moves a.u a.v b.u b.v w
  h : Compatible s.symm (b.q K) (labels φ (next a.g w))
  coeff : ∀ i j z, (Prefix.polynomial a.g w i j).coeff z ∈ ({0,1} : Set ℂ)
  travel : ∀ y, R y = s ∘ m.reverse φ a.g y

namespace Route

variable {a b : Tab ι G} {s : K ≃+* K} {R : (ι → K) → (ι → K)}
    (d : Route a b s R)

include d

section
omit [IsFractionRing (Laurent G) K]

theorem moment_eq (y : ι → K) : moment (b.q K) (R y) = s (moment (a.q K) y) := by
  rw [d.travel]
  exact (d.h.symm.moment _).trans (congrArg s (d.m.moment φ a.g y))

theorem mem_C (y : ι → K) : R y ∈ b.C K ↔ y ∈ a.C K := by
  rw [Tab.C,Tab.C,← moment_ker,← moment_ker,LinearMap.mem_ker,LinearMap.mem_ker,
    d.moment_eq,map_eq_zero_iff _ s.injective]

theorem cycles (y : a.C K) :
    R y.val = (d.m.changeCycles φ a.g d.h y).val := by
  rw [d.travel,d.m.reverse_cycles]
  rfl

theorem mem_Z (y : ι → K) : R y ∈ b.Z K ↔ y ∈ a.Z K := by
  by_cases hy : y ∈ a.C K
  · let t : a.C K := ⟨y,hy⟩
    change R t.val ∈ b.Z K ↔ t.val ∈ a.Z K
    rw [d.cycles,b.mem_Z K _,a.mem_Z K _]
    unfold Tab.π Moves.changeCycles
    rw [d.h.symm.ker,LinearMap.mem_ker,LinearMap.mem_ker,
      d.m.natural φ a.g a.hu a.hv b.hu b.hv,
      map_eq_zero_iff _ (d.m.classes φ a.g).injective]
  have hn : R y ∉ b.C K := fun h => hy ((d.mem_C y).mp h)
  have h₁ : R y ∉ b.Z K := by
    rintro ⟨u,hu⟩
    exact hn (hu ▸ (show b.embed K u ∈ b.C K from u.val.property))
  have h₂ : y ∉ a.Z K := by
    rintro ⟨u,hu⟩
    exact hy (hu ▸ (show a.embed K u ∈ a.C K from u.val.property))
  exact iff_of_false h₁ h₂

end

theorem low :
    ∃ A : Matrix (ι × Bool) (ι × Bool) (Laurent G),
      (∀ i j z, (A i j).coeff z ∈ ({0,1} : Set ℂ)) ∧
      ∀ y ∈ a.Z K, b.lowR K (s ∘ (A.map φ *ᵥ a.lowL K y)) = R y := by
  obtain ⟨A,hA,h⟩ := d.m.change_matrix φ a.g a.hu a.hv b.hu b.hv d.h
    (a.nontrivial K) (b.nontrivial K)
  refine ⟨A,hA,?_⟩
  rintro _ ⟨u,rfl⟩
  let u' := d.m.changeKernel φ a.g a.hu a.hv b.hu b.hv d.h u
  have hu : s ∘ (A.map φ *ᵥ a.coord K u) = b.coord K u' := by
    change s ∘ (A.map φ *ᵥ coordinates a.hu a.hv (a.nontrivial K) u) = _
    rw [h]
    funext i
    exact s.apply_symm_apply _
  rw [a.lowL_apply K u,hu,b.lowR_apply K u']
  exact (d.cycles u.val).symm

omit [IsFractionRing (Laurent G) K]

theorem middle :
    ∃ A : Matrix ι ι (Laurent G),
      (∀ i j z, (A i j).coeff z ∈ ({0,1} : Set ℂ)) ∧
      ∀ y ∈ a.C K, b.midR K (s ∘ (A.map φ *ᵥ a.midL K y)) - R y ∈ b.Z K := by
  refine ⟨Prefix.polynomial a.g d.w,d.coeff,?_⟩
  intro y hy
  let v : a.C K := ⟨y,hy⟩
  rw [show R y = _ from d.cycles v]
  exact b.midR_apply K _ _ (d.m.change_middle_any φ a.g a.hu a.hv b.hu b.hv d.h
    v _ (a.midL_apply K v).symm).symm

theorem top :
    ∃ A : Matrix Unit Unit (Laurent G),
      (∀ i j z, (A i j).coeff z ∈ ({0,1} : Set ℂ)) ∧
      ∀ y, b.topR K (s ∘ (A.map φ *ᵥ a.topL K y)) - R y ∈ b.C K := by
  refine ⟨1,?_,?_⟩
  · rintro ⟨⟩ ⟨⟩ z
    rw [Matrix.one_apply_eq,AddMonoidAlgebra.one_def]
    by_cases hz : z = 0 <;> simp [hz,Ne.symm]
  intro y
  apply b.topR_apply K
  rw [d.moment_eq,Matrix.map_one _ (map_zero φ) (map_one φ),Matrix.one_mulVec]
  rfl

end Route
end Reverse
end IET.Extraction
end
