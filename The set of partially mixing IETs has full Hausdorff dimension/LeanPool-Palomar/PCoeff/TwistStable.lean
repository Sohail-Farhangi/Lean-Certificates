module

public import PMix.CountStable

/-! # First representatives persist when all limiting relations persist -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Twist

open PMix.Sectors Period
open scoped Classical Matrix
variable {d : ℕ}


theorem first_rel {R : ℕ → Fin d → ℝ} {r : Fin d → ℝ} (hr : Tendsto R atTop (𝓝 r))
    (hu : ∀ j a b, coord r a = coord r b → coord (R j) a = coord (R j) b) (c : Count d) :
    ∀ᶠ j in atTop, first (R j) (coord (R j) c) = first r (coord r c) := by
  obtain ⟨k,hk⟩ := codes_surj c
  have he : ∃ m, coord r (listCodes d m) = coord r c := ⟨k,by rw [hk]⟩
  have hc (a : Count d) : Tendsto (fun j ↦ coord (R j) a) atTop (𝓝 (coord r a)) := by
    change Tendsto (fun j ↦ ∑ i, a i • R j i) atTop (𝓝 (∑ i, a i • r i))
    exact tendsto_finsetSum _ fun i _ ↦ (tendsto_pi_nhds.mp hr i).const_smul _
  have h (m : Fin (Nat.find he)) : ∀ᶠ j in atTop,
      coord (R j) (listCodes d m) ≠ coord (R j) c := by
    have hn := Nat.find_min he m.isLt
    filter_upwards [((hc (listCodes d m)).sub (hc c)).eventually_ne (sub_ne_zero.mpr hn)] with j hj e
    exact hj (sub_eq_zero.mpr e)
  filter_upwards [eventually_all.mpr h] with j hj
  have hw := hu j _ _ (Nat.find_spec he)
  have hv : ∃ m, coord (R j) (listCodes d m) = coord (R j) c := ⟨_,hw⟩
  have hm : Nat.find hv = Nat.find he := le_antisymm (Nat.find_min' hv hw)
    (not_lt.mp fun hlt ↦ hj ⟨_,hlt⟩ (Nat.find_spec hv))
  rw [first,dite_eq_left hv,first,dite_eq_left he,hm]


theorem first_joint {X : Type*} [MeasurableSpace X] {r : X → Fin d → ℝ} {y : X → ℝ}
    (hr : Measurable r) (hy : Measurable y)
    (hi : ∀ x, ∃ c, coord (r x) c = y x) :
    Measurable (fun x ↦ first (r x) (y x)) := by
  have he (x : X) : ∃ k, coord (r x) (listCodes d k) = y x := by
    obtain ⟨c,hc⟩ := hi x
    obtain ⟨k,hk⟩ := codes_surj c
    exact ⟨k,by rw [hk,hc]⟩
  have h : Measurable (fun x ↦ Nat.find (he x)) := by
    refine measurable_to_countable' fun k ↦ ?_
    have eq : (fun x ↦ Nat.find (he x)) ⁻¹' {k} =
        {x | coord (r x) (listCodes d k) = y x} ∩
        ⋂ m : Fin k, {x | coord (r x) (listCodes d m) = y x}ᶜ := by
      ext x
      simp only [mem_preimage,mem_singleton_iff,mem_inter_iff,mem_ofPred_eq,mem_iInter,mem_compl_iff]
      constructor
      · intro e
        subst k
        exact ⟨Nat.find_spec (he x), fun m ↦ Nat.find_min (he x) m.isLt⟩
      rintro ⟨ha,hb⟩
      exact le_antisymm (Nat.find_min' (he x) ha) (not_lt.mp fun hlt ↦ hb ⟨_,hlt⟩ (Nat.find_spec (he x)))
    rw [eq]
    exact (measurableSet_eq_fun (mcoord hr _) hy).inter (MeasurableSet.iInter fun m ↦
      (measurableSet_eq_fun (mcoord hr _) hy).compl)
  simp only [first,dite_eq_left (he _)]
  exact (measurable_of_countable _).comp h

end PMix.Twist
