module
public import Katznelson.Tetrahedron
public import Revision.TMotion

/-! Integral four-row certificates for the second sphere in Lemma 27.1. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Charts
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Eleven

abbrev Row := ℤ × ℤ × ℤ

def atV (r : Row) (x : Vec) : ℝ := r.1*x 0 + r.2.1*x 1 + r.2.2*x 2

def det (a b c : Row) : ℤ :=
  a.1 * (b.2.1*c.2.2 - b.2.2*c.2.1) - a.2.1 * (b.1*c.2.2 - b.2.2*c.1)
    + a.2.2 * (b.1*c.2.1 - b.2.1*c.1)

theorem dep (a b c d : Row) (x : Vec) :
    (det b c d : ℝ) * atV a x - det a c d * atV b x +
      det a b d * atV c x - det a b c * atV d x = 0 := by
  unfold atV det
  push_cast
  ring

def oriented (a b c d : Row) : Prop :=
  0 < det b c d ∧ det a c d < 0 ∧ 0 < det a b d ∧ det a b c < 0

instance oriDec (a b c d : Row) : Decidable (oriented a b c d) := by
  unfold oriented; infer_instance

theorem meet {a b c d : Row} (h : oriented a b c d) {x : Vec} (hx : UnitVec x) :
    0 < atV a x ∨ 0 < atV b x ∨ 0 < atV c x ∨ 0 < atV d x := by
  by_contra! hn
  obtain ⟨ha,hb,hc,hd⟩ := h
  have ha' : 0 < (det b c d : ℝ) := by exact_mod_cast ha
  have hb' : (det a c d : ℝ) < 0 := by exact_mod_cast hb
  have hc' : 0 < (det a b d : ℝ) := by exact_mod_cast hc
  have hd' : (det a b c : ℝ) < 0 := by exact_mod_cast hd
  have h₁ := mul_nonpos_of_nonneg_of_nonpos ha'.le hn.1
  have h₂ := mul_nonneg_of_nonpos_of_nonpos hb'.le hn.2.1
  have h₃ := mul_nonpos_of_nonneg_of_nonpos hc'.le hn.2.2.1
  have h₄ := mul_nonneg_of_nonpos_of_nonpos hd'.le hn.2.2.2
  have e := dep a b c d x
  have ea : atV a x = 0 := (mul_eq_zero.mp (le_antisymm h₁ (by linarith))).resolve_left ha'.ne'
  have eb : atV b x = 0 := (mul_eq_zero.mp (le_antisymm (by linarith) h₂)).resolve_left hb'.ne
  have ec : atV c x = 0 := (mul_eq_zero.mp (le_antisymm h₃ (by linarith))).resolve_left hc'.ne'
  have all (w : Row) : atV w x = 0 := by
    have ew := dep a b c w x
    simp only [ea,eb,ec,mul_zero,sub_zero,add_zero,zero_sub,neg_eq_zero] at ew
    exact (mul_eq_zero.mp ew).resolve_left hd'.ne
  have e₀ : x 0 = 0 := by simpa [atV] using all (1,0,0)
  have e₁ : x 1 = 0 := by simpa [atV] using all (0,1,0)
  have e₂ : x 2 = 0 := by simpa [atV] using all (0,0,1)
  simp [UnitVec,e₀,e₁,e₂] at hx

end Katznelson.Eleven.Charts
end
