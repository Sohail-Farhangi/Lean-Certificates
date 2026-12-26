module

public import IET.ExtractionMeasurableRatio

/-! # Extension of the scalar regularity structure and return to the base -/

@[expose] public section
noncomputable section
namespace IET.Extraction.Regular

open Filter MeasureTheory Module

variable {X K E : Type*} [MeasurableSpace X] [Field K] [Field E] [Algebra K E]
    {J : Regular X K} {u v : X → E}

def extension (J : Regular X K) (E : Type*) [Field E] [Algebra K E] : Regular X E where
  reg := Local J.Ratio
  const a := localize (Bounded.const J a).ratio
  add hu hv := hu.map₂ hv (· + ·) (fun _ _ => Ratio.add)
  mul hu hv := hu.map₂ hv (· * ·) (fun _ _ => Ratio.mul)
  inv hu := hu.map (·⁻¹) (fun _ => Ratio.inv)
  test := by
    intro u hu
    obtain ⟨g,t,hg,ht,hc,he⟩ := hu
    have hv : {x | u x = 0} = ⋃ i, t i ∩ {x | g i x = 0} := by
      ext x
      simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff]
      constructor
      · intro hx
        obtain ⟨i,hi⟩ := hc x
        exact ⟨i,hi,(he i x hi).symm.trans hx⟩
      · rintro ⟨i,hi,h⟩
        exact (he i x hi).trans h
    rw [hv]
    exact MeasurableSet.iUnion (fun i => (ht i).inter (hg i).test)
  glue := by
    intro u v hu hv t ht _
    apply Local.join
    refine local_of_cover (fun b : Bool => if b then u else v)
      (fun b => if b then t else tᶜ) ?_ ?_ (fun x => ?_) ?_
    · rintro (_|_)
      exact hv
      exact hu
    · rintro (_|_)
      exact ht.compl
      exact ht
    · by_cases hx : x ∈ t
      · exact ⟨true,hx⟩
      · exact ⟨false,hx⟩
    · rintro (_|_) x hx
      · exact ite_eq_right hx
      · exact ite_eq_left hx

theorem extension_glues (J : Regular X K) (E : Type*) [Field E] [Algebra K E] :
    (J.extension E).Glues :=
  by
    intro f g hg t ht hc he
    exact Local.join ⟨g,t,hg,ht,hc,he⟩

theorem embed (E : Type*) [Field E] [Algebra K E] {f : X → K} (hf : J.reg f) :
    (J.extension E).reg (fun x => algebraMap K E (f x)) := by
  apply localize
  simpa only [Algebra.smul_def,mul_one] using ((Bounded.const J (1 : E)).smul hf).ratio

/-- On the locus where a ratio takes values in the embedded base field,
one pivot on the denominator suffices to recover the base coordinate. -/
theorem Ratio.readback (hu : J.Ratio u) :
    ∃ g : X → K, J.reg g ∧ ∀ x t, u x = algebraMap K E t → g x = t := by
  obtain ⟨a,b,ha,hb,h⟩ := hu
  obtain ⟨A,hA,ha'⟩ := ha.span
  obtain ⟨B,hB,hb'⟩ := hb.span
  let S := A ⊔ B
  let v (x) : S := ⟨a x, Submodule.mem_sup_left (ha' x)⟩
  let w (x) : S := ⟨b x, Submodule.mem_sup_right (hb' x)⟩
  have hv : J.Vec v := ha.restrict _ _
  have hw : J.Vec w := hb.restrict _ _
  obtain ⟨L,hL,h₁⟩ := hw.pivot
  refine ⟨_,(hL.apply hv).scalar,fun x t hx => ?_⟩
  have he : v x = t • w x := by
    apply Subtype.ext
    change a x = t • b x
    rw [(h x).2,hx,Algebra.smul_def,mul_comm]
  have hn : w x ≠ 0 := fun h₀ => (h x).1 (congrArg Subtype.val h₀)
  rw [he,map_smul,h₁ x hn,smul_eq_mul,mul_one]

theorem Glues.descend (hj : J.Glues) {f : X → K}
    (hf : (J.extension E).reg (fun x => algebraMap K E (f x))) : J.reg f := by
  obtain ⟨g,t,hg,ht,hc,he⟩ := hf
  choose h hh he' using fun i => (hg i).readback
  exact hj h hh t ht hc (fun i x hx => (he' i x _ (he i x hx).symm).symm)

end IET.Extraction.Regular
end
