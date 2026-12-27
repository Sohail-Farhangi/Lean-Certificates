module
public import Revision.VStep

/-! A link to the identity gives arbitrarily late pointwise returns. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function



open Drive Lifting

def TopTests (n : ℕ) (R : Set ℕ) :=
  ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] (S : System Y),
    RankLE n S → ∀ y, ∀ V ∈ 𝓝 y, ∀ L : ℕ, ∃ t ∈ R, L < t ∧ S t y ∈ V

theorem TopTests.recurrent {n : ℕ} {R} (h : TopTests n R)
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y]
    {S : System Y} (hy : RankLE n S) : S.Recurrent R := by
  rintro U hu ⟨x,hx⟩
  obtain ⟨t,ht,hp,ht'⟩ := h S hy x U (hu.mem_nhds hx) 0
  exact ⟨t,ht,hp,x,hx,ht'⟩

theorem link_returns {A : Type} [Group A] [TopologicalSpace A] {a b : A}
    {X : Type} [MetricSpace X] {S : System X} {R : Set ℕ}
    (h : (b,(1:E S)) ∈ links a S) (hr : Captures R a b)
    (x : X) (V : Set X) (hv : V ∈ 𝓝 x) (L : ℕ) :
    ∃ t ∈ R, L < t ∧ S t x ∈ V := by
  obtain ⟨U,hu,he⟩ := hr
  have ht : (fun p : E S => p.val x) ⁻¹' V ∈ 𝓝 (1:E S) :=
    ((continuous_apply x).comp (em S).continuous).continuousAt hv
  obtain ⟨_,⟨hh,hv'⟩,n,hn,rfl⟩ := mem_closure_iff_nhds.mp (Set.mem_iInter.mp h (L+1))
    _ (prod_mem_nhds hu ht)
  change L+1 ≤ n at hn
  exact ⟨n,he _ (by omega) hh,hn,hv'⟩

end Katznelson.Hull
end
