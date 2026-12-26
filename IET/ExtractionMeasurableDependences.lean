module

public import IET.ExtractionMeasurableExtension

/-! # Measurable K-linear dependences in an extension field -/

@[expose] public section
noncomputable section
namespace IET.Extraction.Regular

open Filter MeasureTheory Module

variable {X K E : Type*} [MeasurableSpace X] [Field K] [Field E] [Algebra K E]
    {J : Regular X K} {u v : X → E}

variable {ι : Type*} [Fintype ι] {f : X → ι → E}

theorem Bounded.dependences (hf : ∀ i, J.Bounded (fun x => f x i)) :
    J.Good (fun x => LinearMap.ker (Fintype.linearCombination K (f x))) := by
  classical
  have aux (s : Finset ι) : ∃ S : Submodule K E, FiniteDimensional K S ∧
      ∀ i ∈ s, ∀ x, f x i ∈ S := by
    induction s using Finset.induction_on with
    | empty => exact ⟨⊥,inferInstance,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨S,hS,h⟩ := ih
      obtain ⟨T,hT,h'⟩ := (hf i).span
      refine ⟨S ⊔ T,inferInstance,fun j hj x => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact Submodule.mem_sup_right (h' x)
      · exact Submodule.mem_sup_left (h _ hj x)
  obtain ⟨S,hS,h⟩ := aux Finset.univ
  let z (i) (x) : S := ⟨f x i,h i (Finset.mem_univ _) x⟩
  have hz (i) : J.Vec (z i) := (hf i).restrict S _
  have he (x) : LinearMap.ker (Fintype.linearCombination K (fun i => z i x)) =
      LinearMap.ker (Fintype.linearCombination K (f x)) := by
    ext v
    rw [LinearMap.mem_ker,LinearMap.mem_ker,← map_eq_zero_iff S.subtype S.subtype_injective]
    simp only [Fintype.linearCombination_apply,map_sum,map_smul,Submodule.coe_subtype,z]
  simpa only [he] using (columns z hz).ker

theorem Ratio.dependences (hf : ∀ i, J.Ratio (fun x => f x i)) :
    J.Good (fun x => LinearMap.ker (Fintype.linearCombination K (f x))) := by
  classical
  unfold Ratio at hf
  choose a b ha hb he using hf
  let t (x) := ∏ i, b i x
  let z (x) (i) := a i x * ∏ j ∈ Finset.univ.erase i, b j x
  have hz (i) : J.Bounded (fun x => z x i) :=
    (ha i).mul (Bounded.prod _ b hb)
  have ht (x) : t x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (he i x).1
  have hu (x) (i) : z x i = t x * f x i := by
    unfold z t
    rw [← Finset.mul_prod_erase Finset.univ (fun j => b j x) (Finset.mem_univ i),
      (he i x).2,mul_right_comm]
  have hk (x) : LinearMap.ker (Fintype.linearCombination K (z x)) =
      LinearMap.ker (Fintype.linearCombination K (f x)) := by
    ext v
    simp only [LinearMap.mem_ker,Fintype.linearCombination_apply,hu,← mul_smul_comm,
      ← Finset.mul_sum,mul_eq_zero,ht x,false_or]
  simpa only [hk] using Bounded.dependences hz

theorem Glues.local_reg (h : J.Glues) {g : X → K} (hg : Local J.reg g) : J.reg g := by
  obtain ⟨f,t,hf,ht,hc,he⟩ := hg
  exact h f hf t ht hc he

theorem Glues.local_good (h : J.Glues) {A : Type*} [AddCommGroup A] [Module K A]
    {W : X → Submodule K A} (hw : Local J.Good W) : J.Good W := by
  classical
  obtain ⟨f,t,hf,ht,hc,he⟩ := hw
  unfold Good at hf
  choose p hp hp' using hf
  let k (x : X) := Nat.find (hc x)
  have hk (n) : MeasurableSet {x | k x = n} := by
    have hv : {x | k x = n} = t n ∩ ⋂ i : ℕ, ⋂ (_ : i < n), (t i)ᶜ := by
      ext x
      simp only [k,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff,
        Nat.find_eq_iff]
    rw [hv]
    exact (ht n).inter (MeasurableSet.iInter (fun i => MeasurableSet.iInter
      (fun _ => (ht i).compl)))
  refine ⟨fun x => p (k x) x,?_,fun x => ?_⟩
  · intro v r
    exact h (fun n x => r (p n x v)) (fun n => hp n v r) _ hk (fun x => ⟨k x,rfl⟩)
      (fun i x hi => by simp only [show k x = i from hi])
  · rw [he (k x) x (Nat.find_spec (hc x))]
    exact hp' _ _

theorem Glues.dependences (h : J.Glues)
    (hf : ∀ i, (J.extension E).reg (fun x => f x i)) :
    J.Good (fun x => LinearMap.ker (Fintype.linearCombination K (f x))) := by
  classical
  change ∀ i, Local J.Ratio (fun x => f x i) at hf
  unfold Local at hf
  choose g t hg ht hc he using hf
  let u (n : ι → ℕ) (x : X) (i : ι) := g i (n i) x
  apply h.local_good
  refine local_of_cover (fun n x => LinearMap.ker (Fintype.linearCombination K (u n x)))
    (fun n => ⋂ i, t i (n i)) (fun n => Ratio.dependences (f := u n) (fun i => hg _ _))
    (fun n => MeasurableSet.iInter (fun i => ht i (n i))) ?_ ?_
  · intro x
    choose n hn using fun i => hc i x
    exact ⟨n,Set.mem_iInter.mpr hn⟩
  · intro n x hx
    have hh : f x = u n x := funext fun i => he i _ x (Set.mem_iInter.mp hx i)
    rw [hh]

end IET.Extraction.Regular
end
