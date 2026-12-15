module

public import NilBohr.FiniteOrder

/-!
# Distal actions by independent powers

For a system with a finite order, the pointwise closure of any group of
coordinatewise powers consists of invertible maps. Its elements do not
have to be continuous. We use right multiplication, which is continuous
for the topology of pointwise convergence.
-/

@[expose] public section

namespace NilBohr.HKM

open Set Function FiberRecurrence Face

variable {X ι : Type} [TopologicalSpace X]

/-- A pair of distinct points remains in a closed subset disjoint from
the diagonal under every common iterate. -/
def Distal (T : X ≃ₜ X) : Prop :=
  ∀ x y : X, x ≠ y → ∃ D : Set (X × X), IsClosed D ∧ (∀ z, (z,z) ∉ D) ∧
    ∀ k : ℤ, ((T ^ k) x,(T ^ k) y) ∈ D

theorem distal_of_order [CompactSpace X] [T2Space X] {T : X ≃ₜ X} {n : ℕ}
    (h : ∀ x y, Rel T n x y → x = y) : Distal T := by
  intro x y hne
  have hf : FactorMap T T id := ⟨continuous_id, surjective_id,fun _ => rfl⟩
  obtain ⟨D,hd,hxy,hdis,_,hshift⟩ := disjoint_pair hf h x y hne
  exact ⟨D,hd,hdis,hshift _ _ hxy⟩

/-- A family of continuous powers with exponents given by the weights
in S, closed pointwise in the space of all maps. -/
def envelope (T : X ≃ₜ X) (S : Set (ι → ℤ)) : Set ((ι → X) → ι → X) :=
  closure ((fun w => ⇑(skew T w)) '' S)

theorem stable {T : X ≃ₜ X} {S : Set (ι → ℤ)} {A : Set (ι → X)}
    (hc : IsClosed A) (h : ∀ w ∈ S, MapsTo (skew T w) A A)
    {p : (ι → X) → ι → X} (hp : p ∈ envelope T S) : MapsTo p A A := by
  intro z hz
  refine closure_minimal (t := (fun q => q z) ⁻¹' A) ?_
    (hc.preimage (continuous_apply z)) hp
  rintro _ ⟨w,hw,rfl⟩
  exact h w hw hz

theorem closed_comp {T : X ≃ₜ X} {S : Set (ι → ℤ)}
    (ha : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S)
    {p q} (hp : p ∈ envelope T S) (hq : q ∈ envelope T S) : p ∘ q ∈ envelope T S := by
  have hc : Continuous (fun f : (ι → X) → ι → X => f ∘ q) :=
    continuous_pi fun z => continuous_apply _
  refine closure_minimal (t := (fun f => f ∘ q) ⁻¹' envelope T S) ?_
    (isClosed_closure.preimage hc) hp
  rintro _ ⟨a,ha',rfl⟩
  have hc' : Continuous (fun f : (ι → X) → ι → X => (skew T a) ∘ f) :=
    continuous_pi fun z => (skew T a).continuous.comp (continuous_apply _)
  refine MapsTo.closure ?_ hc' hq
  rintro _ ⟨b,hb,rfl⟩
  exact ⟨a+b,ha a ha' b hb,funext fun v => funext fun i =>
    (zpow_zpow_apply T (a i) (b i) (v i)).symm⟩

theorem Distal.idempotent {T : X ≃ₜ X} (hd : Distal T) {S : Set (ι → ℤ)}
    {p} (hp : p ∈ envelope T S) (h : p ∘ p = p) : p = id := by
  funext v i
  by_contra hne
  obtain ⟨D,hc,hdis,hD⟩ := hd _ _ hne
  have hmem : (p (p v) i,p v i) ∈ D := by
    let f := fun q : (ι → X) → ι → X => (q (p v) i,q v i)
    have hf : Continuous f := ((continuous_apply i).comp (continuous_apply _)).prodMk
      ((continuous_apply i).comp (continuous_apply _))
    refine closure_minimal (t := f ⁻¹' D) ?_ (hc.preimage hf) hp
    rintro _ ⟨a,_,rfl⟩
    exact hD (a i)
  have he : p (p v) = p v := congrFun h v
  rw [he] at hmem
  exact hdis _ hmem

variable [CompactSpace X] [T2Space X]

theorem Distal.inverse {T : X ≃ₜ X} (hd : Distal T) {S : Set (ι → ℤ)}
    (ha : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) {p} (hp : p ∈ envelope T S) :
    ∃ q ∈ envelope T S, q ∘ p = id ∧ p ∘ q = id := by
  let E := envelope T S
  let : Semigroup ((ι → X) → ι → X) :=
    { mul := fun f g => f ∘ g, mul_assoc := fun _ _ _ => rfl }
  have hc : ∀ g : (ι → X) → ι → X, Continuous (· * g) :=
    fun g => continuous_pi fun z => continuous_apply (g z)
  let J := (fun q : (ι → X) → ι → X => q * p) '' E
  have hJ : IsCompact J := isClosed_closure.isCompact.image (hc p)
  have hmul : ∀ f ∈ J, ∀ g ∈ J, f * g ∈ J := by
    rintro _ ⟨r,hr,rfl⟩ _ ⟨s,hs,rfl⟩
    exact ⟨_, closed_comp ha (closed_comp ha hr hp) hs, rfl⟩
  obtain ⟨e, ⟨q,hq,he⟩, hid⟩ := exists_idempotent_in_compact_subsemigroup hc J
    ⟨_, p, hp, rfl⟩ hJ hmul
  subst e
  have hqp : q ∘ p = id := hd.idempotent (closed_comp ha hq hp) hid
  refine ⟨q,hq,hqp,hd.idempotent (closed_comp ha hp hq) ?_⟩
  funext v
  exact congrArg p (congrFun hqp (q v))

theorem Distal.reflect_mem {T : X ≃ₜ X} (hd : Distal T) {S : Set (ι → ℤ)}
    (ha : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S)
    (A : Set (ι → X)) (hc : IsClosed A) (h : ∀ w ∈ S, MapsTo (skew T w) A A)
    (v z : ι → X) (hz : z ∈ closure ((fun w => skew T w v) '' S))
    (hA : z ∈ A) : v ∈ A := by
  have he : z ∈ (fun q => q v) '' envelope T S := by
    refine closure_minimal ?_ (isClosed_closure.isCompact.image (continuous_apply v)).isClosed hz
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨_, subset_closure ⟨w,hw,rfl⟩,rfl⟩
  obtain ⟨p,hp,rfl⟩ := he
  obtain ⟨q,hq,hqp,_⟩ := hd.inverse ha hp
  exact (show q (p v) = v from congrFun hqp v) ▸ stable hc h hq hA

/-- On a distal system the face orbit is minimal even for a point
outside the space of dynamical cubes. -/
theorem Distal.face_reflect {T : X ≃ₜ X} (hd : Distal T)
    (A : Set (Cube ι X)) (hc : IsClosed A)
    (h : ∀ w, MapsTo (face T w) A A)
    (v z : Cube ι X) (hz : z ∈ closure (range fun w => face T w v))
    (hA : z ∈ A) : v ∈ A := by
  let S := range (fun w : ι → ℤ => fun s : Finset ι => ∑ i ∈ s, w i)
  have ha : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S := by
    rintro _ ⟨w,rfl⟩ _ ⟨u,rfl⟩
    exact ⟨w+u,by funext s; simp [Finset.sum_add_distrib]⟩
  refine hd.reflect_mem ha A hc ?_ v z (closure_mono ?_ hz) hA
  · rintro _ ⟨w,rfl⟩
    exact h w
  · rintro _ ⟨w,rfl⟩
    exact ⟨_,⟨w,rfl⟩,rfl⟩

end NilBohr.HKM
