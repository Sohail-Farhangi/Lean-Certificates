module
public import Katznelson.GatePrint

/-! Lemma 17.1, including the orientation change from signed differences to positive distances. -/
@[expose] public section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

open Reading
namespace Canvas
variable {C : Canvas}

theorem single (r : Record) (a : ℤ)
    (d : C.Addressed a (a+r.d) {r} (spike r.first)) :
    C.J (a+r.d) = C.J a → C.Z (a+r.d) - C.Z a = Reading.unit r.bit := by
  intro h
  obtain ⟨he,hs⟩ := decode d h
  obtain ⟨hr,hv⟩ := hs r (Set.mem_singleton _)
  exact he.trans ((spike_sum _ hr).trans hv)

theorem double (r s : Record) (hne : r.bit ≠ s.bit) (a : ℤ)
    (d : C.Addressed a (a+(r.d-s.d)) {r,s} (fun t => spike r.first t - spike s.first t)) :
    C.color (a+(r.d-s.d)) ≠ C.color a := by
  intro h
  obtain ⟨he,hs⟩ := decode d (congrArg Prod.fst h)
  obtain ⟨hr,hv⟩ := hs r (by simp)
  obtain ⟨hw,hu⟩ := hs s (by simp)
  have hz : C.Z (a+(r.d-s.d)) = C.Z a := congrArg Prod.snd h
  simp only [hz,sub_self,sub_smul,Finset.sum_sub_distrib,spike_sum _ hr,spike_sum _ hw,
    hv,hu] at he
  exact hne (unit_inj (sub_eq_zero.mp he.symm))

theorem proper (r s : Record) (hne : r.bit ≠ s.bit)
    (d : ∀ a, C.Addressed a (a+(r.d-s.d)) {r,s}
      (fun t => spike r.first t - spike s.first t)) (a : ℤ) :
    C.color (a+((r.d-s.d).natAbs : ℤ)) ≠ C.color a := by
  rw [Int.natCast_natAbs]
  rcases le_total 0 (r.d-s.d) with hp|hm
  · rw [abs_of_nonneg hp]
    exact double r s hne a (d a)
  rw [abs_of_nonpos hm]
  have h := double r s hne _ (d (a+ -(r.d-s.d)))
  rw [neg_add_cancel_right] at h
  exact Ne.symm h

end Canvas

end Katznelson.Palette
end
