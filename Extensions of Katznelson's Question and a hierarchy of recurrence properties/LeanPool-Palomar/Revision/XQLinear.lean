module
public import Revision.XQGeneric

/-! Linear saturation with simultaneous centered polynomial conditions on the context factor. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X} [Fact (Distal T)]

variable {I : Type} [Fintype I] {u : I → ℤ}
theorem linear (hm : T.Minimal) (hu : Injective u) (hn : ∀ i, u i ≠ 0)
    {V : I → Set X} (hv : ∀ i, IsOpen (V i))
    {U W : Set X} (ho : IsOpen U) (hw : IsOpen W) (hs : Whole T W)
    {x : X} (hb : x ∈ U) (hwx : x ∈ W) (hx : ∀ i, x ∈ nearSet T (V i))
    (P : Finset (Polynomial ℤ)) (hp : ∀ p ∈ P, p.eval 0 = 0) (l : ℤ) :
    ∃ n : ℤ, l ≤ n ∧ ∃ z ∈ U ∩ W, (∀ i, T (u i*n) z ∈ V i) ∧
      ∀ p ∈ P, T (p.eval n) z ∈ W := by
  obtain ⟨z,hz,a,ha,h⟩ := generic_linear hm hu hn hv (ho.inter hw) ⟨hb,hwx⟩ hx (max 0 l)
  obtain ⟨D,hD,hr⟩ := synchronized hm z hw (hs z hz.2) P hp a
  obtain ⟨m,hm',hh⟩ := h D hD
  obtain ⟨k,hk,h'⟩ := hr m
  refine ⟨_,?_,z,hz,hh k hk,h'⟩
  have hpos := ha _ (hD _ hk)
  have ham : 1*m ≤ k*m := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ k by omega)
    ((le_max_left _ _).trans hm')
  omega


end Katznelson.Progression
end
