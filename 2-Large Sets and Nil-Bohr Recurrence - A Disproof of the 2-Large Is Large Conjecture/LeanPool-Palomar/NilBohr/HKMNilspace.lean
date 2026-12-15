module

public import NilBohr.HKMCorners

/-!
# The dynamical nilspace of a finite-order minimal system

Vertices are subsets of the set of axes. A map of discrete cubes is a
cube morphism precisely when it pulls back integer linear forms to
integer affine forms. The corner condition tests the lower faces,
with axes other than the omitted one indexed by an arbitrary bijection.
-/

@[expose] public section

namespace NilBohr.HKM

open Set Function FiberRecurrence Face

abbrev Vertex (n : ℕ) := Finset (Fin n)

/-- Equivalently, the pullback of each individual coordinate is integer
affine. The displayed version tests all integer linear combinations. -/
def CubeMap {m n : ℕ} (f : Vertex m → Vertex n) : Prop :=
  ∀ w : Fin n → ℤ, ∃ a : ℤ, ∃ v : Fin m → ℤ, ∀ s,
    (∑ i ∈ f s, w i) = a + ∑ i ∈ s, v i

/-- Choose one of the two parallel faces and apply a map on that face. -/
def onFace {X : Type} {n : ℕ} (g : X → X) (i : Fin n) (b : Bool) (v : V n X) : V n X :=
  fun s => if decide (i ∈ s) = b then g (v s) else v s

variable {X : Type} [TopologicalSpace X] {n m : ℕ}

/-- A compact ergodic nilspace of degree at most d, on a given compact
metrizable space. Erasing the omitted axis in a lower face repeats its
values along that axis. This is equivalent to indexing that face by
the remaining axes, using the composition axiom in both directions. -/
structure Nilspace (X : Type) [TopologicalSpace X] (d : ℕ) where
  cubes : ∀ n : ℕ, Set (V n X)
  closed : ∀ n, IsClosed (cubes n)
  constant : ∀ n x, (fun _ => x) ∈ cubes n
  ergodic : ∀ v, v ∈ cubes 1
  compose : ∀ {m n} (f : Vertex m → Vertex n), CubeMap f →
    ∀ v ∈ cubes n, v ∘ f ∈ cubes m
  completion : ∀ {n} (v : V n X), (∀ i : Fin n, eraseFace i v ∈ cubes n) →
    ∃ u ∈ cubes n, upToTop v u
  uniqueness : ∀ u ∈ cubes (d+1), ∀ v ∈ cubes (d+1), upToTop v u → v = u

/-- A homeomorphism and its inverse act as translations of height one. -/
def Translation {d : ℕ} (C : Nilspace X d) (T : X ≃ₜ X) : Prop :=
  ∀ k : ℤ, ∀ n : ℕ, ∀ i : Fin n, ∀ b, ∀ v ∈ C.cubes n, onFace (T ^ k) i b v ∈ C.cubes n

theorem map_cube (T : X ≃ₜ X) {f : Vertex m → Vertex n} (hf : CubeMap f) :
    MapsTo (fun v => v ∘ f) (Q T (Fin n)) (Q T (Fin m)) := by
  have hc : Continuous (fun v : V n X => v ∘ f) := continuous_pi fun _ => continuous_apply _
  apply MapsTo.closure _ hc
  rintro _ ⟨w,x,rfl⟩
  obtain ⟨a,v,he⟩ := hf w
  refine ⟨v,(T ^ a) x,?_⟩
  funext s
  change (T ^ (∑ i ∈ f s,w i)) x = (T ^ (∑ i ∈ s,v i)) ((T ^ a) x)
  rw [zpow_zpow_apply,he,add_comm]

theorem all_edges (T : X ≃ₜ X) (hm : ForwardMinimal T) (v : V 1 X) :
    v ∈ Q T (Fin 1) := by
  let f := fun x => fun s : Vertex 1 => if (0 : Fin 1) ∈ s then x else v ∅
  have hc : Continuous f := by
    apply continuous_pi
    intro i
    by_cases hi : 0 ∈ i
    · simp only [f, hi, ↓reduceIte]
      exact continuous_id
    · simp only [f, hi, ↓reduceIte]
      exact continuous_const
  have he : v = f (v Finset.univ) := by
    funext s
    by_cases hs : 0 ∈ s
    · have ht : s = Finset.univ := Finset.eq_univ_of_forall (fun i => by
        rw [Subsingleton.elim i 0]; exact hs)
      simp [ht,f]
    · have ht : s = ∅ := Finset.eq_empty_of_forall_notMem fun i => by
        rw [Subsingleton.elim i 0]; exact hs
      simp [ht,f]
  rw [he]
  refine minimal_image_subset hm f hc _ isClosed_closure (v ∅) ?_ _
  intro n
  refine subset_closure ⟨fun i => if (0 : Fin 1) = i then (n : ℤ) else 0,v ∅,?_⟩
  funext s
  change (if (0 : Fin 1) ∈ s then _ else _) =
    (T ^ (∑ i ∈ s,if (0 : Fin 1) = i then (n : ℤ) else 0)) (v ∅)
  by_cases hs : 0 ∈ s <;> simp only [hs, Finset.sum_ite_eq, ↓reduceIte, FiberRecurrence.zpow_iterate,
    zpow_zero, Homeomorph.one_apply]

theorem onFace_cube (T : X ≃ₜ X) (k : ℤ) (i : Fin n) (b : Bool) (v : V n X)
    (hv : v ∈ Q T (Fin n)) : onFace (T ^ k) i b v ∈ Q T (Fin n) := by
  cases b
  · have he : onFace (T ^ k) i false v =
        diag T k (face T (fun j => if i = j then -k else 0) v) := by
      funext s
      change (if decide (i ∈ s) = false then (T ^ k) (v s) else v s) =
        (T ^ k) ((T ^ (∑ j ∈ s,if i = j then -k else 0)) (v s))
      by_cases hs : i ∈ s <;> simp [hs]
    rw [he]
    exact diag_Q T _ (face_Q T _ hv)
  · have he : onFace (T ^ k) i true v = face T (fun j => if i = j then k else 0) v := by
      funext s
      change (if decide (i ∈ s) = true then (T ^ k) (v s) else v s) =
        (T ^ (∑ j ∈ s,if i = j then k else 0)) (v s)
      by_cases hs : i ∈ s <;> simp [hs]
    rw [he]
    exact face_Q T _ hv

variable [CompactSpace X] [T2Space X]

/-- The full nilspace axioms hold for a minimal system of finite order. -/
def dynamical (T : X ≃ₜ X) (hm : ForwardMinimal T) (d : ℕ)
    (h : ∀ x y, Face.Rel T (d+1) x y → x = y) : Nilspace X d where
  cubes := fun n => Q T (Fin n)
  closed := fun _ => isClosed_closure
  constant := fun _ x => constant_Q T x
  ergodic := all_edges T hm
  compose := fun _ hf _ hv => map_cube T hf hv
  completion := complete hm (distal_of_order h)
  uniqueness := fun u hu v hv => unique hm h v u hv hu

theorem translation (T : X ≃ₜ X) (hm : ForwardMinimal T) (d : ℕ)
    (h : ∀ x y, Face.Rel T (d+1) x y → x = y) :
    Translation (dynamical T hm d h) T :=
  fun k _ i b v hv => onFace_cube T k i b v hv

open TopologicalSpace ProLimits

/-- A geometric input restricted to compact ergodic nilspaces endowed
with a minimal translation of height one. -/
def TranslationInput (K : SystemClass) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [Nonempty X] (T : X ≃ₜ X), ForwardMinimal T →
      ∀ d : ℕ, 0 < d → ∀ C : Nilspace X d, Translation C T → IsPro K X T

theorem TranslationInput.finiteOrder {K : SystemClass} (h : TranslationInput K) :
    FiniteOrderInput K := by
  rintro Z _ _ _ _ R hm ⟨n,hn,he⟩
  cases n with
  | zero => omega
  | succ d => exact h Z R hm d (by omega) _ (translation R hm d he)

end NilBohr.HKM
