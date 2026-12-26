module

public import IET.ExtractionModuloRows

/-! # Iterating the twisted equation without freezing the scalar field -/

@[expose] public section
noncomputable section
namespace IET.Extraction

open Filter MeasureTheory Module IET.Coefficient
open scoped Matrix

variable {X G K a b m r : Type*} [AddCommGroup G] [Field K]
    [Fintype a] [Fintype b] {φ : Laurent G →+* K}
    {σ : G → G} {τ : K ≃+* K}

theorem Pulls.identity : Pulls φ id (.refl K) := by
  intro p
  have hid : AddMonoidAlgebra.mapDomain id p = p := by ext; simp
  rw [hid]
  rfl

theorem Pulls.trans {π : G → G} {η : K ≃+* K}
    (hp : Pulls φ π η) (h : Pulls φ σ τ) : Pulls φ (σ ∘ π) (η.trans τ) := by
  intro p
  have he : AddMonoidAlgebra.mapDomain (σ ∘ π) p =
      AddMonoidAlgebra.mapDomain σ (AddMonoidAlgebra.mapDomain π p) := by
    ext
    simp only [AddMonoidAlgebra.coeff_mapDomain,Finsupp.mapDomain_comp]
  rw [he,h _,hp _]
  rfl

theorem Pulls.monomial (h : Pulls φ σ τ) (p : G) (c : ℂ) :
    τ.symm (φ (AddMonoidAlgebra.single (σ p) c)) = φ (AddMonoidAlgebra.single p c) := by
  rw [← AddMonoidAlgebra.mapDomain_single,h _, RingEquiv.symm_apply_apply]

/-- Composition of forward fibre maps. -/
def travel {A : Type*} (S : X → X) (f : X → A → A) (x : X) : ℕ → A → A
  | 0 => id
  | n+1 => f (S^[n] x) ∘ travel S f x n

/-- Composition of forward changes of scalar field. -/
def change (S : X → X) (s : X → K ≃+* K) (x : X) : ℕ → K ≃+* K
  | 0 => .refl K
  | n+1 => (change S s x n).trans (s (S^[n] x))

variable {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [MeasurableSpace X] {μ : Measure X} {S : X → X} {s : X → K ≃+* K}
    {α : X → A → A} {β : X → B → B} {T : X → B →ₗ[K] A} {c : X → K}

def Escaping (μ : Measure X) (S : X → X) (φ : Laurent G →+* K)
    (s : X → K ≃+* K) (c : X → K) : Prop :=
  ∃ (p : X → G) (d : X → ℂ),
    (∀ᵐ x ∂μ, (∃ ρ, Pulls φ ρ (s x).symm) ∧ c x = φ (AddMonoidAlgebra.single (p x) (d x))) ∧
    ∀ᵐ x ∂μ, Escapes (fun n => ∏ i ∈ Finset.range n, d (S^[i] x))

theorem Twisted.long (ht : Twisted μ S α β c T) (hS : MeasurePreserving S μ μ)
    (hc : Escaping μ S φ s c)
    (ha : ∀ᵐ x ∂μ, ∀ t : K, ∀ a : A, α x (t • a) = s x t • α x a) :
    ∀ᵐ x ∂μ, ∃ (p : ℕ → G) (ρ : ℕ → G → G) (d : ℕ → ℂ), Escapes d ∧
      ∀ n, Pulls φ (ρ n) (change S s x n).symm ∧ ∀ v,
        travel S α x n (T x v) =
          change S s x n (φ (AddMonoidAlgebra.single (p n) (d n))) •
            T (S^[n] x) (travel S β x n v) := by
  obtain ⟨q,d,hq,hd⟩ := hc
  have hall := ae_all_iff.mpr fun n => (hS.iterate n).quasiMeasurePreserving.ae
    (hq.and (ht.and ha))
  filter_upwards [hall,hd] with x hx hesc
  let t (n : ℕ) := ∏ i ∈ Finset.range n, d (S^[i] x)
  have aux (n : ℕ) : ∃ (p : G) (ρ : G → G), Pulls φ ρ (change S s x n).symm ∧ ∀ v,
      travel S α x n (T x v) =
        change S s x n (φ (AddMonoidAlgebra.single p (t n))) •
          T (S^[n] x) (travel S β x n v) := by
    induction n with
    | zero =>
      refine ⟨0,id,Pulls.identity,fun v => ?_⟩
      simp [change,travel,t,← AddMonoidAlgebra.one_def]
    | succ n ih =>
      obtain ⟨p,ρ,hρ,hh⟩ := ih
      obtain ⟨⟨⟨θ,hθ⟩,he⟩,ht',ha'⟩ := hx n
      have hρ' : Pulls φ (ρ ∘ θ) (change S s x (n+1)).symm := hθ.trans hρ
      refine ⟨p + (ρ ∘ θ) (q (S^[n] x)),_,hρ',fun v => ?_⟩
      have ht'₀ : t (n+1) = t n * d (S^[n] x) := Finset.prod_range_succ _ _
      have hmon := hρ'.monomial (q (S^[n] x)) (d (S^[n] x))
      rw [travel,Function.comp_apply,hh,ha',ht',he,smul_smul,
        ht'₀, ← AddMonoidAlgebra.single_mul_single,map_mul,map_mul,
        show change S s x (n+1) (φ (AddMonoidAlgebra.single ((ρ ∘ θ) (q (S^[n] x)))
          (d (S^[n] x)))) = _ from hmon, Function.iterate_succ_apply',travel]
      rfl
  choose p ρ hp using aux
  exact ⟨p,ρ,t,hesc,hp⟩

end IET.Extraction
end
