module

public import IET.LocalTables

/-! # Three rationally measurable inverse-dual layers

All three layers admit binary Laurent coefficient alphabets. In
particular no bound on the coefficients of the full inverse dual
matrices is required, and no invariant splitting is asserted here.
-/

@[expose] public section
noncomputable section
namespace IET.Extraction

open Filter MeasureTheory Module IET.Flags IET.Slide IET.Vertex IET.Coefficient
open scoped Matrix Classical

variable {X G K ι : Type*} [MeasurableSpace X] [Field K] [Fintype ι]
  [AddCommGroup G] [Algebra (Laurent G) K] [IsFractionRing (Laurent G) K]

local notation "φ" => algebraMap (Laurent G) K

variable [Countable G] {μ : Measure X} {S : X → X}
  {s : X → K ≃+* K} [DecidableEq ι] {β : Motion s (ι → K)}

local notation "𝓡" => rational X G K

open Reverse

theorem reverse_layers [NeZero μ] (hS : MeasurePreserving S μ μ)
    (u v : X → List ι) (g : X → ι → G)
    (hm : ∀ U V q, MeasurableSet {x | u x = U ∧ v x = V ∧ g x = q})
    (ho : ∀ᵐ x ∂μ, OrderList (u x) ∧ OrderList (v x) ∧ ∃ i, g x i ≠ 0)
    (ht : ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < n →
      ∃ (w : ι → List ι) (m : Moves (u x) (v x) (u (S^[n] x)) (v (S^[n] x)) w),
        Compatible (change S s x n).symm (labels φ (g (S^[n] x))) (labels φ (next (g x) w)) ∧
        (∀ i j z, (Prefix.polynomial (g x) w i j).coeff z ∈ ({0,1} : Set ℂ)) ∧
        (∀ y, travel S (act β) x n y = change S s x n ∘ m.reverse φ (g x) y)) :
    ∃ C D, Stable μ S (act β) (𝓡).Good C ∧ Stable μ S (act β) (𝓡).Good D ∧
      Layer μ S G (ι × Bool) s β ⊥ C ∧ Layer μ S G ι s β C D ∧ Layer μ S G Unit s β D ⊤ := by
  obtain ⟨T,hr⟩ := tables hS u v g hm ho ht
  refine ⟨_,_,T.stable hr (Tab.Z K) (fun d => d.mem_Z),
    T.stable hr (Tab.C K) (fun d => d.mem_C),?_,?_,?_⟩
  · refine ⟨_,_,T.hom (Tab.lowL K),T.hom (Tab.lowR K),.of_forall ?_,?_⟩
    · rintro x _ ⟨u,rfl⟩
      rw [(T.atX x).lowL_apply K u,(T.atX x).lowR_apply K u,sub_self]
      exact Submodule.zero_mem _
    filter_upwards [hr] with x hx n hn
    obtain ⟨A,hA,h⟩ := (hx n hn).some.low
    refine ⟨A,hA,fun v hv => ?_⟩
    rw [h v hv,sub_self]
    exact Submodule.zero_mem _
  · refine ⟨_,_,T.hom (Tab.midL K),T.hom (Tab.midR K),.of_forall ?_,?_⟩
    · intro x y hy
      exact (T.atX x).midR_apply K ⟨y,hy⟩ _ ((T.atX x).midL_apply K ⟨y,hy⟩)
    exact hr.mono fun x hx n hn => (hx n hn).some.middle
  refine ⟨_,_,T.hom (Tab.topL K),T.hom (Tab.topR K),.of_forall ?_,?_⟩
  · intro x y _
    exact (T.atX x).topR_apply K y _ rfl
  filter_upwards [hr] with x hx n hn
  obtain ⟨A,hA,h⟩ := (hx n hn).some.top
  exact ⟨A,hA,fun y _ => h y⟩

end IET.Extraction
end
