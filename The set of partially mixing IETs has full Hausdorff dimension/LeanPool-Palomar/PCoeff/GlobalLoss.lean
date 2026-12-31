module

public import PCoeff.Maximize
public import PCoeff.Loss

/-! # From the class losses to both global losses -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
namespace Partition
variable (A : Partition k) (S : A.index → Section k)


variable {c : ℝ}

theorem losses (hc : 0 < c) (hk : 4 ≤ k)
    (h : ∀ i, AtLeast k (fun u ↦ inClass (A.cls i) false (pm u)) c)
    (hw : ∃ i, AtMost k (fun u ↦ inClass (A.cls i) true (both u)) c) :
    ∀ g, Expansion k (P k g) c ∧ Expansion k (D k g) c := by
  apply four hk hc
  · intro t ht ht'
    have hi := eventually_all.mpr (fun i ↦ h i t ht ht')
    filter_upwards [hi,unit_small] with u hu hunit
    have he := A.formula (g:=false) (F:=pm u) (fun _ h ↦ ⟨u,hunit.1,hunit.2,h⟩)
    let f := fun i ↦ inClass (A.cls i) false (pm u)
    obtain ⟨i,_,hm⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    have hi : P k false u = f i := he.trans (le_antisymm
      (iSup_le fun j ↦ hm j (Finset.mem_univ j)) (le_iSup f i))
    rw [hi]
    exact hu i
  obtain ⟨i,hi⟩ := hw
  intro t ht
  filter_upwards [hi t ht] with u hu
  exact hu.trans (ENNReal.toReal_mono (D_ne_top (by omega : 1 ≤ k)) class_le)

end Partition
end PMix.Fixed
