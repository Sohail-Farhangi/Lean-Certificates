module

public import PMix.RegularErgodic
public import PMix.UnitPhase
public import PMix.HeightRecurrence

/-! # The regular IETs have no nontrivial measurable eigenvalues -/
@[expose] public section
noncomputable section
open PMix.Tower PMix.Wedge PMix.Window PMix.Rauzy MeasureTheory Set Filter Topology
namespace PMix.Reversal

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A}

theorem Chain.eigenvalue (P : Chain x D δ σ h ω) {z : ℂ} {f : ℝ → ℂ}
    (hf : EigenFunction (exchange (evenOrder n) x) z f) : z = 1 := by
  obtain ⟨c,hc,hr⟩ := P.all_returns
  have ht (i : Fin (n+2)) : Tendsto (fun b ↦ z^(P.clock b i)) atTop (𝓝 1) :=
    (hr (fun _ ↦ i)).eigen hc (exchange_preserves _ P.norm) hf
  have hu := unit_of_powers (P.clock_top (fun _ ↦ 0)) (ht 0)
  by_contra hz
  obtain ⟨t,hs,rfl⟩ := exists_phase hu hz
  apply P.regular.escape hs
  intro i
  simpa only [phase_pow,P.clock_eq,mul_comm t] using ht i

theorem regular_eigenvalue (hx : x ∈ regularParameters n) {z : ℂ} {f : ℝ → ℂ}
    (hf : EigenFunction (exchange (evenOrder n) x) z f) : z = 1 := by
  obtain ⟨_,_,_,_,_,_,_,⟨P⟩⟩ := chain_exists hx
  exact P.eigenvalue hf

end PMix.Reversal
