module

public import IET.ExtractionModuloIterate

/-! # Finite-coefficient obstruction for an extracted rational map

Sections and tests may use redundant ambient coordinates, and the long
matrices need not be invertible on those coordinates. No measurable
choice of the long products is necessary.
-/

@[expose] public section
noncomputable section
namespace IET.Extraction

open Filter MeasureTheory Module IET.Coefficient
open scoped Matrix

variable {X G K a b m r : Type*} [AddCommGroup G] [Field K]
    [Fintype a] [Fintype b] {φ : Laurent G →+* K}
    {σ : G → G} {τ : K ≃+* K}

variable [Countable G] [Algebra (Laurent G) K] [IsFractionRing (Laurent G) K]
    [MeasurableSpace X] {μ : Measure X} {S : X → X} {s : X → K ≃+* K}
    {α : X → (m → K) → (m → K)} {β : X → (r → K) → (r → K)}
    {T : X → (r → K) →ₗ[K] (m → K)} {c : X → K}

local notation "φ₀" => algebraMap (Laurent G) K
local notation "𝓡" => rational X G K

/-- A rational section and test reading every long product as a Laurent
matrix with a finite coefficient alphabet. -/
def Presented (μ : Measure X) (S : X → X) (G a : Type*) [AddCommGroup G] [Countable G]
    [Algebra (Laurent G) K] [IsFractionRing (Laurent G) K] [Fintype a]
    (s : X → K ≃+* K) (α : X → (m → K) → (m → K)) : Prop :=
  ∃ (L : X → (m → K) →ₗ[K] (a → K)) (D : X → (a → K) →ₗ[K] (m → K))
    (A : X → ℕ → Matrix a a (Laurent G)) (E : Set ℂ),
    E.Finite ∧ (rational X G K).Hom L ∧ (rational X G K).Hom D ∧
    (∀ᵐ x ∂μ, ∀ v, D x (L x v) = v) ∧
    (∀ᵐ x ∂μ, ∀ n : ℕ, 0 < n → ∀ i j g, (A x n i j).coeff g ∈ E) ∧
    (∀ᵐ x ∂μ, ∀ n : ℕ, 0 < n → Realizes (algebraMap (Laurent G) K)
      (change S s x n).symm (A x n) (L x) (D (S^[n] x)) (travel S α x n))

variable [IsFiniteMeasure μ] [NeZero μ] [Fintype m] [Fintype r]

set_option maxHeartbeats 900000 in
theorem no_twisted (hS : MeasurePreserving S μ μ)
    (hA : Presented μ S G a s α) (hB : Presented μ S G b s β)
    (ha : ∀ᵐ x ∂μ, ∀ t : K, ∀ v : m → K, α x (t • v) = s x t • α x v)
    (hi : ∀ᵐ x ∂μ, Function.Injective (α x) ∧ α x 0 = 0)
    (hc : Escaping μ S φ₀ s c)
    (ht : Twisted μ S α β c T) (hm : (𝓡).Hom T)
    (hn : ∀ᵐ x ∂μ, T x ≠ 0) : False := by
  classical
  obtain ⟨L,D,A,E,hE,hL,hD,h₁,hae,hrea⟩ := hA
  obtain ⟨R,C,B,F,hF,hR,hC,h₂,hbe,hreb⟩ := hB
  obtain ⟨q,P,hq,hP,hp⟩ := clear_matrix _ (hL.comp (hm.comp hC))
  obtain ⟨d,Y,_,hY,hy⟩ := clear_matrix D hD
  obtain ⟨e,Z,_,_,hz⟩ := clear_matrix R hR
  have h := transport_obstruction hS (IsFractionRing.injective (Laurent G) K)
    (hE.union hF) A B q P Z Y hq hP hY
    (hae.mono fun _ h n hn i j g => Or.inl (h n hn i j g))
    (hbe.mono fun _ h n hn i j g => Or.inr (h n hn i j g))
  have hh := ae_all_iff.mpr fun n => (hS.iterate n).quasiMeasurePreserving.ae (h₁.and hi)
  obtain ⟨x,hx,⟨p,ρ,t,ht',hall⟩,hr,hs,hu,hv,hx'⟩ :=
    (h.and ((ht.long hS hc ha).and (hrea.and (hreb.and (h₂.and (hn.and hh)))))).exists
  have hinj (n : ℕ) : Function.Injective (travel S α x n) ∧ travel S α x n 0 = 0 := by
    induction n with
    | zero => exact ⟨Function.injective_id,rfl⟩
    | succ n ih =>
      refine ⟨(hx' n).2.1.comp ih.1,?_⟩
      rw [travel,Function.comp_apply,ih.2,(hx' n).2.2]
  apply hx p ρ t ht'
  intro n hn
  exact modulo_of_twisted (hall n).1 (hr n hn) (hs n hn)
    hu (hx' n).1 (hp x).1 (hp _).1 (hy _).1 (hz x).1
    (hp x).2 (hp _).2 (hz x).2 (hy _).2 (hall n).2 hv (hinj n).1 (hinj n).2

end IET.Extraction
end
