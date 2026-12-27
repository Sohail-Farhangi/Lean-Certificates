module
public import Revision.XQFiber

/-! Include the open base set as the distinct zero speed in a nondegenerate progression. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X} [Fact (Distal T)]

variable {I : Type} [Fintype I] {u : I → ℤ}

theorem late_zero (hu : Injective u) (hn : ∀ i, u i ≠ 0)
    {V : I → Set X} (hv : ∀ i, IsOpen (V i))
    {U : Set X} (ho : IsOpen U)
    {x : X} (hb : x ∈ U) (hx : ∀ i, x ∈ nearSet T (V i)) (l : ℤ) :
    ∃ n : ℤ, l ≤ n ∧ ∃ z ∈ U, ∀ i, T (u i*n) z ∈ V i := by
  let v : Option I → ℤ := fun i => i.elim 0 u
  let W : Option I → Set X := fun i => i.elim U V
  have hi : Injective v := by
    intro i j
    cases i with
    | none =>
      cases j with
      | none => exact fun _ => rfl
      | some j => exact fun he => (hn j he.symm).elim
    | some i =>
      cases j with
      | none => exact fun he => (hn i he).elim
      | some j => exact fun he => congrArg some (hu he)
  have hw (i : Option I) : IsOpen (W i) := by
    cases i
    · exact ho
    exact hv _
  have hx' (i : Option I) : x ∈ nearSet T (W i) := by
    cases i
    · exact near_self hb
    exact hx _
  obtain ⟨n,h,z,hz⟩ := late hi hw hx' l
  exact ⟨n,h,z,by simpa only [show W none = U from rfl,show v none = 0 from rfl,zero_mul,T.zero] using hz none,
    fun i => hz (some i)⟩


end Katznelson.Progression
end
