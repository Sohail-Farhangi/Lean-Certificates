module

public import IET.ExtractionMeasurableSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Choosing measurable frames by finite pivot tests -/

@[expose] public section
noncomputable section
namespace IET.Extraction

open Filter MeasureTheory Module

variable {X K A B C : Type*} [MeasurableSpace X] [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]

namespace Regular

variable {J : Regular X K} {u v : X → K} {a b : X → A}
  {f g : X → A →ₗ[K] B} {l : X → B →ₗ[K] C}

theorem Vec.ite (ha : J.Vec a) (hb : J.Vec b) {s : Set X} (hs : MeasurableSet s)
    [DecidablePred (· ∈ s)] : J.Vec (fun x => if x ∈ s then a x else b x) := by
  intro p
  simp only [apply_ite p]
  exact J.glue (ha p) (hb p) s hs

/-- Choose a successful candidate on the locus where one succeeds. -/
theorem select {ι : Type*} [Fintype ι] (z : ι → X → A) (hz : ∀ i, J.Vec (z i))
    (P : X → A → Prop) (hm : ∀ i, MeasurableSet {x | P x (z i x)}) :
    ∃ a : X → A, J.Vec a ∧ ∀ x, (∃ i, P x (z i x)) → P x (a x) := by
  classical
  have aux (s : Finset ι) :
      ∃ a : X → A, J.Vec a ∧ ∀ x, (∃ i ∈ s, P x (z i x)) → P x (a x) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,J.constant 0,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨b,hb,h⟩ := ih
      refine ⟨_,(hz i).ite hb (hm i),fun x hx => ?_⟩
      split
      · assumption
      · rename_i hn
        apply h
        obtain ⟨j,hj,h'⟩ := hx
        exact ⟨j, (Finset.mem_insert.mp hj).resolve_left (by rintro rfl; exact hn h'), h'⟩
  simpa using aux Finset.univ

theorem columns {ι : Type*} [Fintype ι] (z : ι → X → A) (hz : ∀ i, J.Vec (z i)) :
    J.Hom (fun x => Fintype.linearCombination K (fun i => z i x)) := by
  intro w
  simp only [Fintype.linearCombination_apply]
  exact Vec.sum Finset.univ (fun i x => w i • z i x) (fun i => (hz i).smul (J.const _))

variable [FiniteDimensional K A] {U V : X → Submodule K A}

/-- A frame of the specified size on exactly the stratum of that rank. -/
theorem Good.frame (hU : J.Good U) (n : ℕ) :
    ∃ L : X → (Fin n → K) →ₗ[K] A, J.Hom L ∧
      ∀ x, finrank K (U x) = n → Function.Injective (L x) ∧ LinearMap.range (L x) = U x := by
  classical
  obtain ⟨p,hp,h⟩ := hU
  let e := finBasis K A
  let z (i : Fin n → Fin (finrank K A)) (x : X) :=
    Fintype.linearCombination K (fun j => p x (e (i j)))
  have hz (i) : J.Hom (z i) := columns _ (fun j => hp (e (i j)))
  let P (x : X) (f : (Fin n → K) →ₗ[K] A) :=
    Function.Injective f ∧ LinearMap.range f = U x
  have hm (i) : MeasurableSet {x | P x (z i x)} := by
    have hu : J.Good U := ⟨p,hp,h⟩
    simp only [P,← LinearMap.ker_eq_bot,le_antisymm_iff,bot_le,and_true]
    exact (((hz i).ker.le J.bot)).inter
      ((((hz i).range).le hu).inter (hu.le (hz i).range))
  obtain ⟨L,hL,h₁⟩ := select z (fun i => (hz i).vec) P hm
  refine ⟨L,of_vec hL,fun x hx => h₁ x ?_⟩
  let s := Set.range (fun i => p x (e i))
  have hs : Submodule.span K s = U x := by
    change Submodule.span K (Set.range ((p x) ∘ e)) = U x
    rw [Set.range_comp, ← Submodule.map_span, e.span_eq, Submodule.map_top, (h x).range]
  have he := Submodule.exists_fun_fin_finrank_span_eq K s
  rw [hs,hx] at he
  obtain ⟨v,hv,hspan,hlin⟩ := he
  choose i hi using (show ∀ j, ∃ i, p x (e i) = v j from hv)
  refine ⟨i,?_⟩
  unfold P z
  simp only [hi,Fintype.range_linearCombination]
  exact ⟨linearIndependent_iff_injective_fintypeLinearCombination.mp hlin,hspan⟩

end Regular
end IET.Extraction
end
