module

public import NilBohr.HKMCorrection

/-!
# The short test for translations

Testing a translation on the graph of each d-cube suffices. We can
restrict to smaller cubes, then pass to higher dimensions by completing
corners and using uniqueness on the upper faces.
-/

@[expose] public section

namespace NilBohr.HKM

open Set Function FiberRecurrence Face

variable {X : Type} {m n d : ℕ}

theorem tail_sum (s : Vertex (n+1)) (w : Fin (n+1) → ℤ) :
    (∑ i ∈ s, w i) = (if 0 ∈ s then w 0 else 0) + ∑ j ∈ tailSet s, w j.succ := by
  have he : (tailSet s).map (Fin.succEmb n) = s.erase 0 := by
    ext i
    cases i using Fin.cases <;> simp [tailSet]
  have hh : (∑ j ∈ tailSet s, w j.succ) = ∑ i ∈ s.erase 0, w i := by
    rw [← he,Finset.sum_map]
    rfl
  rw [hh]
  by_cases h : 0 ∈ s
  · rw [ite_eq_left h,Finset.add_sum_erase _ _ h]
  · rw [ite_eq_right h,zero_add,Finset.erase_eq_of_notMem h]

theorem tail_cube : CubeMap (tailSet (d := n)) := by
  intro w
  refine ⟨0,Fin.cons 0 w,?_⟩
  intro s
  simp [tail_sum s]

def extendAxis (f : Vertex m → Vertex n) (s : Vertex (m+1)) : Vertex (n+1) :=
  if 0 ∈ s then insert 0 ((f (tailSet s)).map (Fin.succEmb n))
  else (f (tailSet s)).map (Fin.succEmb n)

theorem extendAxis_zero (f : Vertex m → Vertex n) (s : Vertex (m+1)) :
    0 ∈ extendAxis f s ↔ 0 ∈ s := by
  by_cases h : 0 ∈ s <;> simp [extendAxis,h]

theorem extendAxis_tail (f : Vertex m → Vertex n) (s : Vertex (m+1)) :
    tailSet (extendAxis f s) = f (tailSet s) := by
  by_cases h : 0 ∈ s <;> simp [extendAxis,h,tailSet_lo,tailSet_hi]

theorem CubeMap.extend {f : Vertex m → Vertex n} (hf : CubeMap f) :
    CubeMap (extendAxis f) := by
  intro w
  obtain ⟨a,v,hv⟩ := hf (fun i => w i.succ)
  refine ⟨a,Fin.cons (w 0) v,?_⟩
  intro s
  rw [tail_sum,extendAxis_tail,hv,tail_sum s]
  simp only [extendAxis_zero,Fin.cons_zero,Fin.cons_succ]
  omega

theorem graphCube_comp (φ : X → X) (v : V n X) (f : Vertex m → Vertex n) :
    graphCube φ (v ∘ f) = graphCube φ v ∘ extendAxis f := by
  funext s
  simp [graphCube,stack,extendAxis_zero,extendAxis_tail]

theorem CubeMap.comp {ℓ : ℕ} {f : Vertex m → Vertex n} {g : Vertex ℓ → Vertex m}
    (hf : CubeMap f) (hg : CubeMap g) : CubeMap (f ∘ g) := by
  intro w
  obtain ⟨a,v,h⟩ := hf w
  obtain ⟨b,u,k⟩ := hg v
  exact ⟨a+b,u,fun s => by rw [comp_apply,h,k,add_assoc]⟩

def upperVertex (s : Vertex n) : Vertex (n+1) := insert 0 (s.map (Fin.succEmb n))

theorem upper_cube : CubeMap (upperVertex (n := n)) := by
  intro w
  refine ⟨w 0,fun i => w i.succ,?_⟩
  intro s
  rw [upperVertex,Finset.sum_insert (by simp),Finset.sum_map]
  rfl

theorem upper_top (s : Vertex n) : upperVertex s = Finset.univ ↔ s = Finset.univ := by
  rw [eq_top,upperVertex,tailSet_hi]
  simp

theorem extend_upper_top (s : Vertex (n+1)) :
    extendAxis upperVertex s = Finset.univ ↔ s = Finset.univ := by
  rw [eq_top,extendAxis_zero,extendAxis_tail,upper_top,← eq_top]

variable [TopologicalSpace X] {T : X ≃ₜ X} {φ : X → X}

theorem lower_factor (v : V (n+1) X) (hv : v ∈ Q T (Fin (n+1))) (i : Fin (n+1)) :
    ∃ u ∈ Q T (Fin n), ∃ f : Vertex (n+1) → Vertex n,
      CubeMap f ∧ eraseFace i v = u ∘ f := by
  let σ := Equiv.swap (0 : Fin (n+1)) i
  refine ⟨_,lower_Q T (map_cube T (reindex_cube σ) hv),tailSet ∘ reindex σ.symm,
    tail_cube.comp (reindex_cube _),?_⟩
  funext s
  have he (t : Vertex (n+1)) : (tailSet t).map (Fin.succEmb n) = t.erase 0 := by
    ext j
    cases j using Fin.cases <;> simp [tailSet]
  change v (s.erase i) = v (reindex σ ((tailSet (reindex σ.symm s)).map (Fin.succEmb n)))
  rw [he]
  congr 1
  ext j
  simp [reindex,σ]

theorem ShortTest.down (ht : ShortTest T (n+1) φ) : ShortTest T n φ := by
  intro v hv
  let f := fun s : Vertex n => s.map (Fin.succEmb n)
  have hf : CubeMap f := fun w => ⟨0,fun i => w i.succ,
    fun s => by rw [zero_add,show f s = _ from rfl,Finset.sum_map]; rfl⟩
  have hh := map_cube T hf.extend ((adjacent_iff _ _ _).mp (ht _ (duplicate T hv)))
  change graphCube φ (stack v v) ∘ extendAxis f ∈ Q T (Fin (n+1)) at hh
  rw [← graphCube_comp,show stack v v ∘ f = v from lo_stack v v] at hh
  exact (adjacent_iff _ _ _).mpr hh

theorem ShortTest.le (ht : ShortTest T n φ) (h : m ≤ n) : ShortTest T m φ := by
  induction h with
  | refl => exact ht
  | step _ ih => exact ih ht.down

variable [CompactSpace X] [T2Space X]

theorem ShortTest.up (H : FiniteOrder T d) (ht : ShortTest T n φ) (hn : d ≤ n) :
    ShortTest T (n+1) φ := by
  intro v hv
  let z := graphCube φ v
  have hc : Corner T z := by
    intro i
    cases i using Fin.cases with
    | zero =>
      have he : eraseFace 0 z = stack v v := by
        funext s
        have he : tailSet (s.erase 0) = tailSet s := by ext j; simp [tailSet]
        simp [eraseFace,z,graphCube,stack,he]
      rw [he]
      exact duplicate T hv
    | succ i =>
      have he : eraseFace i.succ z = graphCube φ (eraseFace i v) := by
        funext s
        have he : tailSet (s.erase i.succ) = (tailSet s).erase i := by
          ext j
          simp [tailSet]
        simp [eraseFace,z,graphCube,stack,he,(Fin.succ_ne_zero i).symm]
      rw [he]
      obtain ⟨u,hu,f,hf,he⟩ := lower_factor v hv i
      rw [he,graphCube_comp]
      exact map_cube T hf.extend ((adjacent_iff _ _ _).mp (ht _ hu))
  obtain ⟨w,hw,he⟩ := complete H.minimal (distal_of_order H.order) z hc
  have hzu : z ∘ extendAxis upperVertex ∈ Q T (Fin (n+1)) := by
    unfold z
    rw [← graphCube_comp]
    exact (adjacent_iff _ _ _).mp (ht _ (map_cube T upper_cube hv))
  have hmatch := unique H.minimal (fun x y h => H.order x y (h.down (Nat.succ_le_succ hn)))
    _ _ hzu (map_cube T upper_cube.extend hw)
    (fun s hs => he _ (fun h => hs ((extend_upper_top s).mp h)))
  have hfull : z = w := by
    funext s
    by_cases hs : s = Finset.univ
    · subst s
      have hh := congrFun hmatch Finset.univ
      simpa only [comp_apply,(extend_upper_top _).mpr rfl] using hh
    · exact he s hs
  exact (adjacent_iff _ _ _).mpr (show z ∈ Q T _ from hfull.symm ▸ hw)

theorem ShortTest.all (H : FiniteOrder T d) (ht : ShortTest T d φ) (n : ℕ) :
    ShortTest T n φ := by
  rcases le_total n d with h|h
  · exact ht.le h
  · induction h with
    | refl => exact ht
    | step h ih => exact ih.up H h


theorem ShortTest.layer (H : FiniteOrder T d) (ht : ShortTest T d φ)
    (i : Fin n) (b : Bool) (v : V n X) (hv : v ∈ Q T (Fin n)) :
    onFace φ i b v ∈ Q T (Fin n) := by
  let f := fun s : Vertex n =>
    if i ∈ s then insert 0 (s.map (Fin.succEmb n)) else s.map (Fin.succEmb n)
  have hf : CubeMap f := by
    intro w
    refine ⟨0,fun j => w j.succ + if i = j then w 0 else 0,?_⟩
    intro s
    rw [zero_add,Finset.sum_add_distrib,Finset.sum_ite_eq]
    by_cases hs : i ∈ s
    · simp [f,hs,Finset.sum_map,add_comm]
    · simp [f,hs,Finset.sum_map]
  have h := ht.all H n _ hv
  cases b with
  | false =>
    have he : onFace φ i false v = stack (φ ∘ v) v ∘ f := by
      funext s
      by_cases hs : i ∈ s <;> simp [f,hs,onFace,stack,tailSet_hi,tailSet_lo]
    rw [he]
    exact map_cube T hf ((adjacent_iff _ _ _).mp h.swap)
  | true =>
    have he : onFace φ i true v = stack v (φ ∘ v) ∘ f := by
      funext s
      by_cases hs : i ∈ s <;> simp [f,hs,onFace,stack,tailSet_hi,tailSet_lo]
    rw [he]
    exact map_cube T hf ((adjacent_iff _ _ _).mp h)

theorem ShortTest.comp {ψ : X → X} (H : FiniteOrder T d) (hφ : ShortTest T d φ)
    (hψ : ShortTest T d ψ) : ShortTest T d (φ ∘ ψ) := by
  intro v hv
  have h := hψ v hv
  exact Adjacent.glue H.minimal (distal_of_order H.order) h
    (hφ _ (adjacent_right h))

/-- An invertible lift whose inverse also satisfies the short test is
a nilspace translation in the full sense. -/
theorem translation_of_tests (H : FiniteOrder T d) (g : X ≃ₜ X)
    (hf : ShortTest T d g) (hg : ShortTest T d g.symm) :
    Translation (dynamical T H.minimal d H.order) g := by
  intro k
  have h : ShortTest T d (g ^ k : X ≃ₜ X) := by
    refine Int.induction_on k ?_ ?_ ?_
    · rw [zpow_zero]
      exact fun v hv => adjacent_self hv
    · intro m ih
      rw [zpow_add,zpow_one]
      change ShortTest T d ((g ^ (m : ℤ) : X ≃ₜ X) ∘ g)
      exact ih.comp H hf
    · intro m ih
      rw [sub_eq_add_neg,zpow_add,zpow_neg g (1 : ℤ),zpow_one]
      change ShortTest T d ((g ^ (-(m : ℤ)) : X ≃ₜ X) ∘ g.symm)
      exact ih.comp H hg
  exact fun _ i b => h.layer H i b

theorem short_of_translation {g : X ≃ₜ X} (H : FiniteOrder T d)
    (h : Translation (dynamical T H.minimal d H.order) g) (n : ℕ) : ShortTest T n g := by
  intro v hv
  have he : stack v (g ∘ v) = onFace (g ^ (1 : ℤ)) 0 true (stack v v) := by
    funext s
    by_cases hs : 0 ∈ s <;> simp [hs,onFace,stack]
  rw [adjacent_iff,he]
  exact h 1 (n+1) 0 true _ (duplicate T hv)

end NilBohr.HKM
