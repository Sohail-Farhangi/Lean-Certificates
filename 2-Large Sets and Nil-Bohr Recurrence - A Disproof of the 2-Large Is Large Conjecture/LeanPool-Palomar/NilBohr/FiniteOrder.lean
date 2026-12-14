module

public import NilBohr.FaceQuotient
public import NilBohr.CompactQuotient

/-!
# A reduction to the inverse-limit theorem for systems of order d

A compact metrizable minimal system of order d has no nonconstant
(d+1)-cube with a single exceptional vertex. The Host–Kra–Maass structure
theorem presents such a system as an inverse limit of nilsystems. Only
this implication is an input here. We construct the required quotients
and show directly that they have the single exceptional vertex property.
-/

@[expose] public section

namespace NilBohr

open Function Set FiberRecurrence Face TopologicalSpace ProLimits TestFactor

namespace Face

variable {X : Type} [TopologicalSpace X] {T : X ≃ₜ X}

theorem Rel.down {m n : ℕ} {x y : X} (h : Rel T n x y) (hle : m ≤ n) : Rel T m x y := by
  let e : Fin m ↪ Fin n := Fin.castLEEmb hle
  let f := fun v : V n X => fun s : Finset (Fin m) => v (s.map e)
  have hc : Continuous f := continuous_pi fun _ => continuous_apply _
  have he : cut m x y = f (cut n x y) := by
    funext s
    simp [cut,f]
  unfold Rel
  rw [he]
  refine MapsTo.closure ?_ hc h
  rintro _ ⟨w,u,rfl⟩
  refine ⟨w ∘ e,u,?_⟩
  funext s
  change (T ^ (∑ j ∈ s.map e,w j)) u = (T ^ (∑ i ∈ s, w (e i))) u
  rw [Finset.sum_map]

variable [CompactSpace X] [T2Space X]

theorem all_rel_iff (hm : ForwardMinimal T) (x y : X) :
    (∀ n, 2 ≤ n → Rel T n x y) ↔ RegionallyProximalAllOrders T x y := by
  constructor
  · intro h n
    have hh := (h (n+2) (by omega)).down (show n+1 ≤ n+2 by omega)
    let v := cut (n+1) x y
    refine ⟨lo v,hi v,by simp [v,lo,cut],by simp [v,hi,cut],?_,?_⟩
    · intro s hs
      simp [lo,hi,v,cut,hs.ne_empty]
    · refine MapsTo.closure ?_ layers_cont hh
      rintro _ ⟨w,u,rfl⟩
      refine ⟨u,(T ^ w 0) u,fun i => w i.succ,?_⟩
      simp only [layers,lo_face,hi_face,diag_comm]
      rfl
  · intro h n hn
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a,b,hx,hy,he,hab⟩ := h n
      obtain ⟨z,hz,heq⟩ := paired_cubes T hm a b hab
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
      obtain ⟨v,hv,hv₀,hv'⟩ := coalesce T hm z hz x y hx hy he
      have he : v = cut (n+1) x y := by
        funext s
        by_cases hs : s = ∅
        · simp [cut,hs,hv₀]
        · simp [cut,hs,hv' s (Finset.nonempty_iff_ne_empty.mpr hs)]
      unfold Rel
      rwa [← he]

end Face

/-- The inverse-limit implication of the Host–Kra–Maass theorem for
systems of order d, stated for a general class of finite stages.
The dimension n in this statement equals d+1. -/
def FiniteOrderInput (K : SystemClass) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [Nonempty X] (T : X ≃ₜ X), ForwardMinimal T →
      (∃ n : ℕ, 2 ≤ n ∧ ∀ x y, Face.Rel T n x y → x = y) → IsPro K X T

namespace FiniteOrderInput

variable {K : SystemClass}

/-- Quotient by the closed equivalence relation identified by n-cubes. -/
theorem quotient (h : FiniteOrderInput K) (X : Type) [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] [Nonempty X] (T : X ≃ₜ X)
    (hm : ForwardMinimal T) (n : ℕ) (hn : 2 ≤ n) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : MetrizableSpace Y)
      (R : Y ≃ₜ Y) (π : X → Y), FactorMap T R π ∧ IsPro K Y R ∧
        ∀ x y, π x = π y ↔ Face.Rel T n x y := by
  let r := relation T hm n
  let π := Quotient.mk r
  let : MetrizableSpace (Quotient r) := continuous_quotient r (rel_closed T n)
  have hp : Topology.IsQuotientMap π := isQuotientMap_quotient_mk'
  let f := fun k : ℤ => Quotient.lift (s := r) (π ∘ (T ^ k : X ≃ₜ X))
    (fun _ _ he => Quotient.sound (show Face.Rel T n _ _ from
      Rel.invariant (show Face.Rel T n _ _ from he) k))
  have hf (k : ℤ) : Continuous (f k) :=
    hp.continuous_iff.mpr (hp.continuous.comp (T ^ k).continuous)
  have hf' (k : ℤ) : LeftInverse (f (-k)) (f k) := by
    intro z
    obtain ⟨x,rfl⟩ := hp.surjective z
    change π ((T ^ (-k)) ((T ^ k) x)) = π x
    rw [zpow_zpow_apply, neg_add_cancel]
    rfl
  let R : Quotient r ≃ₜ Quotient r := {
    toFun := f 1
    invFun := f (-1)
    left_inv := hf' 1
    right_inv := by simpa only [RightInverse,neg_neg] using hf' (-1)
    continuous_toFun := hf 1
    continuous_invFun := hf (-1)
  }
  have hmap : FactorMap T R π := by
    refine ⟨hp.continuous,hp.surjective,?_⟩
    intro x
    change π (T x) = π ((T ^ (1 : ℤ)) x)
    rw [zpow_one]
  have heq (x y) : π x = π y ↔ Rel T n x y := Quotient.eq
  refine ⟨Quotient r,inferInstance,inferInstance,inferInstance,R,π,hmap,?_,heq⟩
  let : Nonempty (Quotient r) := ⟨π (Classical.arbitrary X)⟩
  refine h _ R (hmap.minimal hm) ⟨n, hn, ?_⟩
  cases n with
  | zero => omega
  | succ n => exact quotient_order hmap hm (fun x y => (heq x y).mpr)

/-- If every finite-stage test agrees, the points are regionally
proximal at every finite order. -/
theorem structureInput (h : FiniteOrderInput K) (X : Type) [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] [Nonempty X] (T : X ≃ₜ X)
    (hm : ForwardMinimal T) (x y : X) (he : Same K T x y) :
    RegionallyProximalAllOrders T x y := by
  apply (all_rel_iff hm _ _).mp
  intro n hn
  obtain ⟨Y,t,c,m,R,π,hf,⟨A⟩,hker⟩ := h.quotient X T hm n hn
  apply (hker x y).mp
  apply A.separate
  intro i
  exact he {
    stage := A.stage i
    belongs := A.belongs i
    p := A.p i ∘ π
    map := ⟨(A.cont i).comp hf.cont,(A.onto i).comp hf.onto,
      fun z => (congrArg (A.p i) (hf.intertwine z)).trans (A.comm i (π z))⟩
  }

end FiniteOrderInput

end NilBohr
