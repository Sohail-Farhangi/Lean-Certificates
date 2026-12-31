module

public import PMix.SameFloor
public import PMix.ChainFactors

/-! # Following a fine floor across at most one new return -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Cuts
open MeasureTheory Filter
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



theorem advance {b : ℕ} {t : ℝ} (ht : t ∈ (P.level p).floorSet I a) :
    (exchange (evenOrder n) x)^[b] t ∈ (P.level p).floorSet I (b+a) := by
  rw [← even_iet]
  obtain ⟨t,ht,rfl⟩ := ht
  exact ⟨t,ht,Function.iterate_add_apply _ _ _ _⟩

theorem after_return {b r : ℕ} {t : ℝ} (ht : t ∈ (P.level p).floorSet I a)
    (he : b+a = r + P.clock p I) :
    ∃ J, (exchange (evenOrder n) x)^[b] t ∈ (P.level p).floorSet J r := by
  rw [← even_iet]
  obtain ⟨t,ht,rfl⟩ := ht
  have hc := (P.level p).path.tower (even_valid _) (P.level p).cut ht
  have hq := (P.level p).path.valid (even_valid _)
  obtain ⟨J,hJ⟩ := hq.top_cover hc.1.2.2.2.1
  refine ⟨J,_,hJ,?_⟩
  rw [← Function.iterate_add_apply,he,Function.iterate_add_apply]
  exact congrArg _ hc.1.2.2.1.symm

theorem follows {s d b : ℕ} (hc : P.parts.Common d 0) (hs : p ≤ s)
    (hb : b ≤ P.clock s 0) (hu : u < P.clock (s+d) J) {y z : ℝ}
    (hy : y ∈ (P.level (s+d)).floorSet J u) (hz : z ∈ (P.level (s+d)).floorSet J u) :
    ∃ I a, a < P.clock p I ∧
      (exchange (evenOrder n) x)^[b] y ∈ (P.level p).floorSet I a ∧
      (exchange (evenOrder n) x)^[b] z ∈ (P.level p).floorSet I a := by
  by_cases hh : b+u < P.clock (s+d) J
  · exact P.same (hs.trans (Nat.le_add_right _ d)) hh (P.advance hy) (P.advance hz)
  let r := b+u-P.clock (s+d) J
  have hr : r < P.clock s 0 := by unfold r; omega
  have step (t : ℝ) (ht : t ∈ (P.level (s+d)).floorSet J u) :
      (exchange (evenOrder n) x)^[b] t ∈ (P.level s).floorSet 0 r := by
    obtain ⟨L,hL⟩ := P.after_return (b:=b) (r:=r) ht (by unfold r; omega)
    have he := P.parts.occ_embeds (Nat.le_add_right _ d) (hc s L)
    have ht' := he.2 r hr
    rw [zero_add] at ht'
    exact ht' hL
  exact P.same hs hr (step _ hy) (step _ hz)

end PMix.Reversal.Chain
