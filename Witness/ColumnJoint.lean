module
public import Witness.Columns
/-! Factoring cylinder probabilities with the two-point fiber. -/
@[expose] public section
noncomputable section
namespace Witness.Clock
open MeasureTheory Filter Finset
variable {X : Type*} [MeasurableSpace X] (C : Clock X)

def law : Measure (X × ZMod 2) := C.R.measure.prod coin
instance : IsProbabilityMeasure C.law := by unfold law; infer_instance

def test (j : ℕ) (p : X × ZMod 2) := (C.read j p.1,p.2)
theorem test_exhausts : Exhausts C.test := C.exhausts.fiber

theorem factor_col {j : ℕ} {I : Finset ℕ} (hi : I ⊆ range (C.radix j)) (A : Set (ℕ × ZMod 2)) :
    C.law.real (C.col j I ∩ (C.test j ⁻¹' A)) =
      C.weight j I * C.law.real (C.test j ⁻¹' A) := by
  let D := fun a : ZMod 2 => {n | (n,a) ∈ A}
  let E := fun a : ZMod 2 => (C.read j ⁻¹' D a) ×ˢ ({a} : Set (ZMod 2))

  have h : C.test j ⁻¹' A = E 0 ∪ E 1 := by
    ext p
    rcases (show ∀ e : ZMod 2, e=0 ∨ e=1 by decide) p.2 with he|he <;>
      simp [E,D,test,he]
  have hd : Disjoint (E 0) (E 1) := by
    exact Set.disjoint_left.mpr fun p h0 h1 =>
      zero_ne_one (α := ZMod 2) (Eq.trans (Eq.symm h0.2) h1.2)
  have hm : MeasurableSet (E 1) := ((C.measurable j)
    (Set.to_countable (D 1)).measurableSet).prod (measurableSet_singleton _)
  have hx (a : ZMod 2) :
      C.law.real (C.col j I ∩ E a) = C.weight j I * C.law.real (E a) := by
    have he : C.col j I ∩ E a =
        ((C.digit j ⁻¹' (I : Set ℕ)) ∩ (C.read j ⁻¹' D a)) ×ˢ ({a} : Set (ZMod 2)) := by
      ext p; simp [col,E,and_assoc]
    rw [he]
    unfold law E
    rw [measureReal_prod_prod,measureReal_prod_prod,C.digit_joint _ hi,mul_assoc]
  rw [h,Set.inter_union_distrib_left,measureReal_union (hd.mono
    Set.inter_subset_right Set.inter_subset_right) ((C.col_meas j I).inter hm),
    measureReal_union hd hm,hx,hx,mul_add]

theorem factor_lower {k j : ℕ} (hk : k ≤ j) {I : Finset ℕ} (hi : I ⊆ range (C.radix j))
    (A : Set (ℕ × ZMod 2)) :
    C.law.real (C.col j I ∩ (C.test k ⁻¹' A)) =
      C.weight j I * C.law.real (C.test k ⁻¹' A) := by
  obtain ⟨g,hg⟩ := C.test_exhausts.refines hk
  rw [hg]
  exact C.factor_col hi (g ⁻¹' A)
end Witness.Clock
