module

public import IET.ExtractionMeasurableCanonical

/-! # Regularity of the canonical projection -/

@[expose] public section
noncomputable section
namespace IET.Extraction.Regular

open Filter MeasureTheory Module

variable {X K ι : Type*} [MeasurableSpace X] [Field K] [Fintype ι]
    {U V : Submodule K (ι → K)} {J : Regular X K}

variable {A : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]

theorem Good.projection {P Q : X → Submodule K A} (hP : J.Good P) (hQ : J.Good Q)
    (hc : ∀ x, IsCompl (P x) (Q x)) :
    J.Hom (fun x => (P x).projection (Q x) (hc x)) := by
  obtain ⟨p,hp,h⟩ := hP
  obtain ⟨q,hq,h'⟩ := hQ
  let f (x) := (p x).coprod (q x)
  have hf : J.Hom f := fun v => (hp v.1).add (hq v.2)
  obtain ⟨g,hg,hg'⟩ := hf.solve
  have he : (fun x => (P x).projection (Q x) (hc x)) =
      (fun x => ((p x).comp (LinearMap.fst K A A)).comp (g x)) := by
    funext x
    ext v
    have hs : v ∈ LinearMap.range (f x) := by
      rw [show f x = (p x).coprod (q x) from rfl,LinearMap.range_coprod,(h x).range,
        (h' x).range,(hc x).sup_eq_top]
      trivial
    obtain ⟨w,rfl⟩ := hs
    let z := g x (f x w)
    have hz : p x z.1 + q x z.2 = f x w := hg' x w
    change (P x).projection (Q x) (hc x) (f x w) = p x z.1
    calc
      _ = (P x).projection (Q x) (hc x) (p x z.1 + q x z.2) := congrArg _ hz.symm
      _ = _ := by rw [map_add,Submodule.projection_apply_of_mem_left (hc x) ((h x).map_mem _),
        Submodule.projection_apply_of_mem_right (hc x) ((h' x).map_mem _),add_zero]
  rw [he]
  exact (hp.comp (J.fixed (LinearMap.fst K A A))).comp hg

omit [FiniteDimensional K A] in
theorem finite_pick {η : Type*} [Finite η] (k : X → η)
    (hk : ∀ i, MeasurableSet {x | k x = i}) (v : η → A) : J.Vec (fun x => v (k x)) := by
  classical
  let := Fintype.ofFinite η
  have he (x) : ∑ i, (if k x = i then v i else 0) = v (k x) := by simp
  have hz (i) : J.Vec (fun x => if k x = i then v i else 0) :=
    (J.constant _).ite (J.constant 0) (hk i)
  simpa only [he] using Vec.sum Finset.univ (fun i x => if k x = i then v i else 0) hz

theorem Good.canonical {W : X → Submodule K (ι → K)} (hw : J.Good W) :
    J.Hom (fun x => canonical (W x)) := by
  classical
  have hm (s : Finset ι) : MeasurableSet {x | s ∈ freeSets (W x)} := by
    have he (x) : s ∈ freeSets (W x) ↔ W x ⊓ coords K s ≤ ⊥ := disjoint_iff.trans
      eq_bot_iff
    simp only [he]
    exact (hw.inf (J.constant_good _)).le J.bot
  have ht (D : Set (Finset ι)) : MeasurableSet {x | freeSets (W x) = D} := by
    have he : {x | freeSets (W x) = D} =
        ⋂ s, {x | s ∈ freeSets (W x) ↔ s ∈ D} := by
      ext x
      simp only [Set.mem_ofPred_eq,Set.mem_iInter]
      exact ⟨fun h _ => by rw [h], Set.ext⟩
    rw [he]
    apply MeasurableSet.iInter
    intro s
    by_cases hs : s ∈ D
    · simpa only [hs,iff_true] using hm s
    · simp only [hs,iff_false]
      exact (hm s).compl
  have hc (D : Set (Finset ι)) :
      ∃ p : Module.End K (ι → K), LinearMap.IsProj (coords K (chooseSet D)) p := by
    obtain ⟨T,hT⟩ := (coords K (chooseSet D)).exists_isCompl
    exact ⟨_,fun v => Submodule.projection_apply_mem hT v,
      fun _ hv => Submodule.projection_apply_of_mem_left hT hv⟩
  choose p hp using hc
  have hg : J.Good (fun x => coords K (supportSet (W x))) :=
    ⟨fun x => p (freeSets (W x)),of_vec (finite_pick _ ht p),fun x => hp _⟩
  exact hg.projection hw (fun x => coord_compl (W x))

end IET.Extraction.Regular
end
