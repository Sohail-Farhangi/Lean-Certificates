module

public import PCoeff.Predecessor

/-! # Recovering the winning side by the sign of the suspension sum -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Suspend
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}


def past (p : Rows (Fin k)) (l : List (Arrow (Fin k))) : Set (Fin k → ℝ) :=
  {x | product ℝ l *ᵥ x ∈ interior (cone p)}

theorem past_open (p : Rows (Fin k)) (l : List (Arrow (Fin k))) :
    IsOpen (past p l) :=
  (isOpen_interior (s:=cone p)).preimage
    (Matrix.toLin' (product ℝ l)).continuous_of_finiteDimensional

theorem past_last (g : Walk p l q) (hp : p.Valid) (hx : x ∈ past p (l++v)) :
    x ∈ past q v := by
  change product ℝ (l++v) *ᵥ x ∈ interior (cone p) at hx
  rw [product_append,← mulVec_mulVec] at hx
  have ht := undo_inside g hp hx
  rw [cancel' g] at ht
  exact ht

theorem past_sign (g : Step p e r) (hp : p.Valid) (hx : x ∈ past p [e]) :
    (e.side = Side.top → (∑ i, x i) ≤ 0) ∧ (e.side = Side.bottom → 0 ≤ ∑ i, x i) := by
  have h : e.matrix ℝ *ᵥ x ∈ cone p := by
    simpa [product] using (interior_subset (s:=cone p) hx)
  rw [← (signed g hp x).lose_tail]
  constructor
  · intro he
    rw [he,Rows.losing]
    exact neg_nonneg.mp (h.2 _)
  intro he
  rw [he,Rows.losing]
  exact h.1 _

theorem past_unique [NeZero k] (g : Step p e r) (h : Step q f r)
    (hp : p.Valid) (hq : q.Valid) (hx : x ∈ past p [e]) (hy : x ∈ past q [f]) :
    e = f ∧ p = q := by
  apply predecessor g h
  by_contra hne
  have he : ∀ z ∈ past p [e] ∩ past q [f], (∑ i, z i) = 0 := by
    intro z hz
    have hh := past_sign g hp hz.1
    have hu := past_sign h hq hz.2
    cases h₁ : e.side <;> cases h₂ : f.side <;> try exact False.elim (hne (h₁.trans h₂.symm))
    · exact le_antisymm (hh.1 h₁) (hu.2 h₂)
    exact le_antisymm (hu.1 h₂) (hh.2 h₁)
  have hs : ∀ᶠ a in 𝓝[>] (0:ℝ), x + a • (1:Fin k → ℝ) ∈ past p [e] ∩ past q [f] := by
    have hc : Continuous (fun a : ℝ ↦ x + a • (1:Fin k → ℝ)) := by fun_prop
    exact (hc.continuousWithinAt (s:=Ioi 0)).eventually
      (((past_open _ _).inter (past_open _ _)).mem_nhds (by simpa using
        (show x ∈ past p [e] ∩ past q [f] from ⟨hx,hy⟩)))
  obtain ⟨a,ha,ha'⟩ := (hs.and self_mem_nhdsWithin).exists
  have ht := he _ ha
  have h₀ := he _ ⟨hx,hy⟩
  simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,
    sum_add_distrib,h₀,zero_add,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  exact (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)) (show 0 < a from ha')).ne ht.symm

end Suspend

end PMix.Fixed
