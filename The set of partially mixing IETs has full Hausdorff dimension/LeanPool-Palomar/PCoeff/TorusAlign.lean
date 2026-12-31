module

public import PCoeff.TorusClass
public import PCoeff.TorusTrim

/-! # A finite aligned covering of an exchange induced by a rotation -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Torus
open PMix.Rauzy PMix.Fixed.Order Suspend PMix.Fixed.Clock Edge Matrix Finset
open scoped Matrix Classical
variable {k m n N : ℕ} {p : Rows (Fin k)} {a b i : Fin k} {A : List (Fin k)}
  {x y z v : Fin k → ℝ} {r s t : ℝ} {u w : List (Fin k)}

variable (h : Axis p a b A A)


include h

theorem aligned (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 ≤ z i) (hr : 0 < r)
    (hl : 0 < m+n) (hn : m+n ≤ N) (hs : ∀ i, 2*|gap a b A m n x| ≤ (1-r)*x i) :
    Aligned p x z (dictionary k N) r := by
  have hh (i : Fin k) (t : ℝ) (ht : t ∈ trim p x (gap a b A m n x) i) :
      ∃ w ∈ dictionary k N, w ≠ [] ∧ Counts p a b A m n w ∧
        ∃ u ∈ piece p.top x i, follows p x w t u := by
    have hh := piece_subset_base h.1.1 (fun j ↦ (h.1.2.2 j).1) hx i
    obtain ⟨ht',he⟩ := pair ht
    obtain ⟨w,hw,hl',hc,hf⟩ := realize h hx (hh ht') (hh he) hn
    exact ⟨w,mem_dict.mpr hw,hl' hl,hc,_,he,hf⟩
  obtain ⟨w,hw,hw',hc,_⟩ := hh a _ ⟨le_rfl,by linarith only [hs a,mul_pos hr (hx a)]⟩
  refine ⟨w,hw,hw',trim p x (gap a b A m n x),?_,trim_lower hz hs⟩
  refine ⟨fun _ _ ht ↦ (pair ht).1,fun _ ↦ measurableSet_Ico,fun i t ht ↦ ?_⟩
  obtain ⟨u,hu,_,hc',he⟩ := hh i t ht
  exact ⟨u,hu,hc'.eq h.1 hc,he⟩

end Torus

end PMix.Fixed
