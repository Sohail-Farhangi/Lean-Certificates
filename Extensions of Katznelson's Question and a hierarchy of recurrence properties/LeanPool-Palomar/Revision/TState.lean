module
public import Revision.TAction

/-! Baire parameter space for simultaneous limits of the generator and all reserved translations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


variable {n : ℕ}
abbrev Item (n : ℕ) := Fin n × Token
abbrev State (n : ℕ) := Motion (X n) × (Item n → Motion (X n))

def tilt (ψ u : Motion (X n)) := ψ*u*ψ⁻¹
def chart (ψ : Motion (X n)) : State n :=
  (tilt ψ (D n),fun j => tilt ψ (J j.1 j.2))

def stages (n : ℕ) := {c : State n | ∃ ψ, Tri ψ 0 ∧ chart ψ = c}
abbrev Space (n : ℕ) := ↥(closure (stages n))

instance realSpace (n : ℕ) : Nonempty (Space n) :=
  ⟨⟨chart 1,subset_closure ⟨1,tri_id,rfl⟩⟩⟩
instance completeSpace (n : ℕ) : IsCompletelyMetrizableSpace (Space n) :=
  isClosed_closure.isCompletelyMetrizableSpace

def genericF (n : ℕ) : Filter (State n) :=
  Filter.map ((↑) : Space n → State n) (residual (Space n))

instance nb (n : ℕ) : (genericF n).NeBot := by
  have : (residual (Space n)).NeBot :=
    ⟨fun he => by
      have hm : (∅ : Set (Space n)) ∈ residual (Space n) := by rw [he]; simp
      exact (dense_of_mem_residual hm).nonempty.ne_empty rfl⟩
  unfold genericF
  infer_instance
instance meets (n : ℕ) : CountableInterFilter (genericF n) := by unfold genericF; infer_instance

theorem often {p : State n → Prop} (ho : IsOpen {c | p c})
    (h : ∀ ψ : Motion (X n), Tri ψ 0 → ∀ U ∈ 𝓝 (chart ψ),
      ∃ φ, Tri φ 0 ∧ chart φ ∈ U ∧ p (chart φ)) :
    ∀ᶠ c in genericF n, p c := by
  apply residual_of_dense_open (ho.preimage (continuous_subtype_val (p := fun x => x ∈ closure (stages n))))
  intro c
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  apply closure_minimal _ isClosed_closure c.property
  rintro _ ⟨ψ,hψ,rfl⟩
  rw [mem_closure_iff_nhds]
  intro U hu
  obtain ⟨φ,hφ,hU,hg⟩ := h ψ hψ U hu
  exact ⟨chart φ,hU,⟨⟨chart φ,subset_closure ⟨φ,hφ,rfl⟩⟩,hg,rfl⟩⟩

theorem permanent {p : State n → Prop} (hc : IsClosed {c | p c})
    (h : ∀ ψ : Motion (X n), Tri ψ 0 → p (chart ψ)) :
    ∀ᶠ c in genericF n, p c := by
  have hi : closure (stages n) ⊆ {c | p c} :=
    closure_minimal (by rintro _ ⟨ψ,hψ,rfl⟩; exact h ψ hψ) hc
  exact Filter.Eventually.of_forall (f := residual (Space n)) (fun c => hi c.property)

theorem tilt_mul (ψ u v : Motion (X n)) : tilt ψ (u*v) = tilt ψ u * tilt ψ v := by
  simp only [tilt]; group

theorem tilt_inv (ψ u : Motion (X n)) : tilt ψ u⁻¹ = (tilt ψ u)⁻¹ := by
  simp [tilt,mul_assoc]

theorem tilt_pow (ψ u : Motion (X n)) (k : ℕ) : tilt ψ (u^k) = (tilt ψ u)^k := by
  induction k with
  | zero => simp [tilt]
  | succ k ih => rw [pow_succ,pow_succ,tilt_mul,ih]

theorem tilt_pair (ψ u v : Motion (X n)) : tilt (ψ*u) v = tilt ψ (tilt u v) := by
  simp [tilt,mul_assoc]

theorem tilt_cont (ψ : Motion (X n)) : Continuous (tilt ψ) :=
  (continuous_const.mul continuous_id).mul continuous_const

end Katznelson.Stack
end
