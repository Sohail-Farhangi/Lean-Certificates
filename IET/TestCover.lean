module
public import IET.ExtractionMeasurableGlue
public import IET.ExtractionMeasurableProduct

/-! # Selecting a regular projection from a countable exhaustive family -/

@[expose] public section
noncomputable section
namespace IET.Extraction.Regular
open MeasureTheory Module
variable {X K A : Type*} [MeasurableSpace X] [Field K] [AddCommGroup A] [Module K A]
  {J : Regular X K}

theorem good_cover [FiniteDimensional K A] (hJ : J.Glues)
    {U : X → Submodule K A} (V : ℕ → X → Submodule K A)
    (hv : ∀ i, J.Good (V i)) (hle : ∀ i x, V i x ≤ U x)
    (hex : ∀ x, ∃ i, V i x = U x) : J.Good U := by
  classical
  let t (i : ℕ) := {x | V i x = U x}
  have ht (i : ℕ) : MeasurableSet (t i) := by
    have he : t i = ⋂ j, {x | V j x ≤ V i x} := by
      ext x
      simp only [t,Set.mem_ofPred_eq,Set.mem_iInter]
      refine ⟨fun h j => h.symm ▸ hle j x,fun h => le_antisymm (hle i x) ?_⟩
      obtain ⟨j,hj⟩ := hex x
      exact hj ▸ h j
    rw [he]
    exact MeasurableSet.iInter fun j => (hv j).le (hv i)
  have hh : ∀ x, ∃ i, x ∈ t i := hex
  let k (x : X) := Nat.find (hh x)
  have hk (n) : MeasurableSet {x | k x = n} := by
    have he : {x | k x = n} = t n ∩ ⋂ i : ℕ, ⋂ (_ : i < n), (t i)ᶜ := by
      ext x
      simp only [k,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff,
        Nat.find_eq_iff]
    rw [he]
    exact (ht n).inter (MeasurableSet.iInter (fun i => MeasurableSet.iInter
      (fun _ => (ht i).compl)))
  unfold Good at hv
  choose p hp hm using hv
  refine ⟨fun x => p (k x) x,?_,fun x => ?_⟩
  · intro a l
    exact hJ (fun i x => l (p i x a)) (fun i => hp i a l) _ hk
      (fun x => ⟨k x,rfl⟩) (fun i x hi => by dsimp only; rw [show k x = i from hi])
  have he : V (k x) x = U x := Nat.find_spec (hh x)
  rw [← he]
  exact hm _ _

theorem good_iSup {ι : Type*} [Countable ι] [FiniteDimensional K A] (hJ : J.Glues)
    (V : ι → X → Submodule K A) (hv : ∀ i, J.Good (V i)) :
    J.Good (fun x => ⨆ i, V i x) := by
  classical
  obtain ⟨f,hf⟩ := exists_surjective_nat (Finset ι)
  have hfin (s : Finset ι) : J.Good (fun x => s.sup (fun i => V i x)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty] using (J.bot (A := A))
    | @insert i s hi ih =>
      simp only [Finset.sup_insert]
      exact (hv i).sup ih
  apply good_cover hJ _ (fun n => hfin (f n))
  · exact fun _ _ => Finset.sup_le fun i _ => le_iSup (fun j => V j _) i
  intro x
  have hc := (Submodule.fg_iff_compact _).mp (IsNoetherian.noetherian (⨆ i, V i x))
  obtain ⟨s,hs⟩ := hc.exists_finset_of_le_iSup (fun j => V j x) le_rfl
  obtain ⟨n,rfl⟩ := hf s
  refine ⟨n,le_antisymm (Finset.sup_le fun i _ => le_iSup (fun j => V j x) i) ?_⟩
  simpa only [Finset.sup_eq_iSup] using hs

end IET.Extraction.Regular
end
