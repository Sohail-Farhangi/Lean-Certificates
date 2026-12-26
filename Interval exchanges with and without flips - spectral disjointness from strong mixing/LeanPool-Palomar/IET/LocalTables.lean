module

public import IET.LocalRoute
public import IET.ExtractionMeasurableGlue

/-! # Countably many configurations suffice for rational measurability -/

@[expose] public section
noncomputable section
namespace IET.Extraction

open Filter MeasureTheory Module IET.Flags IET.Slide IET.Vertex IET.Coefficient
open scoped Matrix Classical

variable {X G K ι : Type*} [MeasurableSpace X] [Field K] [Fintype ι]
  [AddCommGroup G] [Algebra (Laurent G) K] [IsFractionRing (Laurent G) K]

local notation "φ" => algebraMap (Laurent G) K

namespace Reverse

variable [Countable G] {μ : Measure X} {S : X → X}
  {s : X → K ≃+* K} [DecidableEq ι] {β : Motion s (ι → K)}

abbrev Key (ι G : Type*) := List ι × List ι × (ι → G)

local notation "𝓡" => rational X G K

structure Tables (X ι G : Type*) [MeasurableSpace X] [AddCommGroup G] where
  read : X → Key ι G
  meas : ∀ a, MeasurableSet {x | read x = a}
  data : Key ι G → Tab ι G

namespace Tables

variable (T : Tables X ι G)

def atX (x : X) := T.data (T.read x)

omit [DecidableEq ι] in
theorem hom {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (L : Tab ι G → A →ₗ[K] B) : (𝓡).Hom (fun x => L (T.atX x)) := by
  intro v p
  obtain ⟨f,hf⟩ := exists_surjective_nat (Key ι G)
  apply rational_glues (G := G) (fun n (_ : X) => p (L (T.data (f n)) v))
    (fun n => (𝓡).const _) (fun n => {x | T.read x = f n}) (fun n => T.meas _)
  · intro x
    obtain ⟨n,hn⟩ := hf (T.read x)
    exact ⟨n,hn.symm⟩
  intro n x hx
  change T.read x = f n at hx
  exact congrArg (fun i => p (L (T.data i) v)) hx

omit [DecidableEq ι] in
theorem good (U : Tab ι G → Submodule K (ι → K)) : (𝓡).Good (fun x => U (T.atX x)) := by
  let L (t) := (U t).subtype.comp (back (U t).subtype)
  refine ⟨_,T.hom L,fun x => ⟨fun v => (back (U (T.atX x)).subtype v).property,?_⟩⟩
  intro y hy
  exact congrArg (U (T.atX x)).subtype
    (back_inj _ (U (T.atX x)).subtype_injective (⟨y,hy⟩ : U (T.atX x)))

def Routes (μ : Measure X) (S : X → X) {s : X → K ≃+* K} (β : Motion s (ι → K)) :=
  ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < n → Nonempty
    (Route (T.atX x) (T.atX (S^[n] x)) (change S s x n) (travel S (act β) x n))

theorem stable (hr : T.Routes μ S β) (U : Tab ι G → Submodule K (ι → K))
    (hm : ∀ {a b : Tab ι G} {d : K ≃+* K} {R : (ι → K) → (ι → K)}, Route a b d R →
      ∀ y, R y ∈ U b ↔ y ∈ U a) :
    Stable μ S (act β) (𝓡).Good (fun x => U (T.atX x)) := by
  refine ⟨T.good U,?_⟩
  filter_upwards [hr] with x hx
  ext y
  obtain ⟨z,rfl⟩ := (β x).surjective y
  have hh : β x z ∈ U (T.atX (S x)) ↔ z ∈ U (T.atX x) := hm (hx 1 (by decide)).some z
  constructor
  · rintro ⟨w,hw,h⟩
    exact hh.mpr ((β x).injective h ▸ hw)
  exact fun h => ⟨z,hh.mp h,rfl⟩

end Tables

omit [Countable G] [IsFractionRing (Laurent G) K] in
theorem tables [NeZero μ] (hS : MeasurePreserving S μ μ)
    (u v : X → List ι) (g : X → ι → G)
    (hm : ∀ U V q, MeasurableSet {x | u x = U ∧ v x = V ∧ g x = q})
    (ho : ∀ᵐ x ∂μ, OrderList (u x) ∧ OrderList (v x) ∧ ∃ i, g x i ≠ 0)
    (ht : ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < n →
      ∃ (w : ι → List ι) (m : Moves (u x) (v x) (u (S^[n] x)) (v (S^[n] x)) w),
        Compatible (change S s x n).symm (labels φ (g (S^[n] x))) (labels φ (next (g x) w)) ∧
        (∀ i j z, (Prefix.polynomial (g x) w i j).coeff z ∈ ({0,1} : Set ℂ)) ∧
        (∀ y, travel S (act β) x n y = change S s x n ∘ m.reverse φ (g x) y)) :
    ∃ T : Tables X ι G, T.Routes μ S β := by
  obtain ⟨x₀,hu,hv,hg⟩ := ho.exists
  let defaultTab : Tab ι G := ⟨u x₀,v x₀,g x₀,hu,hv,hg⟩
  let key (x : X) : Key ι G := (u x,v x,g x)
  let valid (a : Key ι G) := OrderList a.1 ∧ OrderList a.2.1 ∧ ∃ i, a.2.2 i ≠ 0
  let pack (a : Key ι G) : Tab ι G :=
    if h : valid a then ⟨a.1,a.2.1,a.2.2,h.1,h.2.1,h.2.2⟩ else defaultTab
  have hk (a : Key ι G) : MeasurableSet {x | key x = a} := by
    rcases a with ⟨u',v',g'⟩
    simpa only [key,Prod.mk.injEq] using hm u' v' g'
  let T : Tables X ι G := ⟨key,hk,pack⟩
  have he : ∀ᵐ x ∂μ, (T.atX x).u = u x ∧ (T.atX x).v = v x ∧ (T.atX x).g = g x := by
    filter_upwards [ho] with x hx
    change valid (key x) at hx
    simp only [Tables.atX,T,pack,dite_eq_left hx,key,and_self]
  refine ⟨T,?_⟩
  filter_upwards [ht,he,ae_all_iff.mpr fun n =>
    (hS.iterate n).quasiMeasurePreserving.ae he] with x ht hx hh n hn
  have h := ht n hn
  rw [← hx.1,← hx.2.1,← hx.2.2,← (hh n).1,← (hh n).2.1,← (hh n).2.2] at h
  obtain ⟨w,m,hc,hp,hr⟩ := h
  exact ⟨⟨w,m,hc,hp,hr⟩⟩

end Reverse
end IET.Extraction
end
