module

public import NilBohr.HKMSection
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The group of nilspace translations of a system of finite order

We topologize translations by compact-open convergence of their actions
on X. The inverse is continuous by closed projection with compact fiber.
-/

@[expose] public section

namespace NilBohr.HKM

open Set Function FiberRecurrence Face Topology Filter TopologicalSpace

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {d : ℕ} {T : X ≃ₜ X}

def translationSubgroup (H : FiniteOrder T d) : Subgroup (X ≃ₜ X) where
  carrier := {g | ShortTest T d g ∧ ShortTest T d g.symm}
  one_mem' := ⟨fun _ hv => adjacent_self hv,fun _ hv => adjacent_self hv⟩
  mul_mem' := by
    rintro g h ⟨hg,hg'⟩ ⟨hh,hh'⟩
    exact ⟨ShortTest.comp (φ := g) (ψ := h) H hg hh,
      ShortTest.comp (φ := h.symm) (ψ := g.symm) H hh' hg'⟩
  inv_mem' := by rintro g ⟨h,h'⟩; exact ⟨h',h⟩

/-- The full translation group of this finite-order dynamical nilspace. -/
def Motions (H : FiniteOrder T d) := ↥(translationSubgroup H)

namespace Motions

variable {H : FiniteOrder T d}

instance : Group (Motions H) := inferInstanceAs (Group ↥(translationSubgroup H))

def homeo (g : Motions H) : X ≃ₜ X := g.val

instance : CoeFun (Motions H) (fun _ => X → X) := ⟨fun g => g.homeo⟩

def ofHomeo (H : FiniteOrder T d) (g : X ≃ₜ X) (h : ShortTest T d g)
    (h' : ShortTest T d g.symm) : Motions H := ⟨g,h,h'⟩

theorem test (g : Motions H) : ShortTest T d g := g.property.1

theorem translation (g : Motions H) : Translation (dynamical T H.minimal d H.order) g.homeo :=
  translation_of_tests H g.val g.property.1 g.property.2

@[ext] theorem ext {g h : Motions H} (e : ∀ x, g x = h x) : g = h :=
  Subtype.ext (Homeomorph.ext e)

@[simp] theorem one_apply (x : X) : (1 : Motions H) x = x := rfl

@[simp] theorem mul_apply (g h : Motions H) (x : X) : (g*h) x = g (h x) := rfl

@[simp] theorem inv_apply_apply (g : Motions H) (x : X) : g⁻¹ (g x) = x :=
  g.homeo.symm_apply_apply x

@[simp] theorem apply_inv_apply (g : Motions H) (x : X) : g (g⁻¹ x) = x :=
  g.homeo.apply_symm_apply x

def toMap (g : Motions H) : C(X,X) := ⟨g,g.homeo.continuous⟩

theorem cont (g : Motions H) : Continuous g := g.homeo.continuous

instance : TopologicalSpace (Motions H) := .induced toMap inferInstance

theorem embedding : IsEmbedding (toMap : Motions H → C(X,X)) :=
  ⟨⟨rfl⟩,fun _ _ he => ext fun x => DFunLike.congr_fun he x⟩

instance : T2Space (Motions H) := embedding.t2Space

instance [SecondCountableTopology X] : SecondCountableTopology (Motions H) :=
  embedding.secondCountableTopology

theorem eval_cont : Continuous (fun p : Motions H × X => p.1 p.2) :=
  continuous_eval.comp (embedding.continuous.prodMap continuous_id)

theorem continuous_of_action {Z : Type} [TopologicalSpace Z] {f : Z → Motions H}
    (hc : Continuous (fun p : Z × X => f p.1 p.2)) : Continuous f :=
  embedding.continuous_iff.mpr (ContinuousMap.continuous_of_continuous_uncurry _ hc)

instance : IsTopologicalGroup (Motions H) where
  continuous_mul := by
    apply continuous_of_action
    exact eval_cont.comp ((continuous_fst.comp continuous_fst).prodMk
      (eval_cont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  continuous_inv := by
    apply continuous_of_action
    apply continuous_of_isClosed_graph
    have he : (fun p : Motions H × X => p.1⁻¹ p.2).graph =
        {p : (Motions H × X) × X | p.1.1 p.2 = p.1.2} := by
      ext p
      change p.1.1⁻¹ p.1.2 = p.2 ↔ p.1.1 p.2 = p.1.2
      exact p.1.1.homeo.symm_apply_eq.trans eq_comm
    rw [he]
    exact isClosed_eq (eval_cont.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      (continuous_snd.comp continuous_fst)


/-- A diagonal integer power belongs to the translation group. -/
def step (H : FiniteOrder T d) (n : ℤ) : Motions H :=
  ofHomeo H (T ^ n)
    (map_layer H.minimal _ (T ^ n).continuous (fun x => by
      have h : (T ^ n) ((T ^ (1 : ℤ)) x) = (T ^ (1 : ℤ)) ((T ^ n) x) := by
        rw [zpow_zpow_apply,zpow_zpow_apply,add_comm]
      simpa using h))
    (map_layer H.minimal _ (T ^ n).symm.continuous (fun x => by
      have h : (T ^ (-n)) ((T ^ (1 : ℤ)) x) = (T ^ (1 : ℤ)) ((T ^ (-n)) x) := by
        rw [zpow_zpow_apply,zpow_zpow_apply,add_comm]
      simpa [zpow_neg] using h))

variable [Nonempty X]

/-- Vertical motions are a central subgroup. -/
noncomputable def central (H : FiniteOrder T d) : Multiplicative (FiberGroup H) →* Motions H where
  toFun a :=
    let b := a.toAdd
    let g : X ≃ₜ X := {
      toFun := act b
      invFun := act (-b)
      left_inv := fun x => by rw [← act_add,neg_add_cancel,act_zero]
      right_inv := fun x => by rw [← act_add,add_neg_cancel,act_zero]
      continuous_toFun := b.toMul.cont
      continuous_invFun := (-b).toMul.cont
    }
    ofHomeo H g (map_layer H.minimal _ g.continuous b.toMul.equiv)
      (map_layer H.minimal _ g.symm.continuous (-b).toMul.equiv)
  map_one' := ext fun _ => rfl
  map_mul' := fun _ _ => ext fun _ => rfl

theorem central_apply (a : Multiplicative (FiberGroup H)) (x : X) :
    central H a x = act a.toAdd x := rfl

theorem central_cont (H : FiniteOrder T d) : Continuous (central H) :=
  continuous_of_action (act_cont (H := H))

theorem central_inj (H : FiniteOrder T d) : Injective (central H) := by
  intro a b he
  exact congrArg Multiplicative.ofAdd
    (act_free (a := a.toAdd) (b := b.toAdd) (x := Classical.arbitrary X)
      (congrArg (fun g : Motions H => g (Classical.arbitrary X)) he))

theorem central_comm (a : Multiplicative (FiberGroup H)) (g : Motions H) :
    central H a * g = g * central H a :=
  ext fun x => (g.test.vertical a.toAdd x).symm

end Motions

end NilBohr.HKM
