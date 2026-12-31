module

public import PMix.Follow
public import PMix.ChainFactors

/-! # Uniform thickness for every bad offset in a bounded scale range -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Cuts
open MeasureTheory Filter
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



def fraction (D : Settings A) (δ σ : ℝ) (k : ℕ) := δ*σ / D.B^k * σ

theorem width_lower (p k : ℕ) (J : Fin (n+2)) :
    fraction D δ σ k * P.mesh p ≤ (P.level (p+k)).width J := by
  have hp := P.regular.at_height p
  have hq := P.regular.at_height (p+k)
  have hb := D.two
  have hd := P.regular.rich.pos
  have hs := P.positive
  have hu := (Stretch.words P.regular.rich.adm D.stretch
    (Window.segment ω p k)).grows _ hp.nonneg
  rw [seg_len,← height_add] at hu
  unfold fraction mesh
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left ((P.level p).inside 0) (by positivity)).trans
    ((P.level p).inside_size (P.level (p+k)) P.norm hp hq hd hs (by positivity) hu 0 J)

theorem stable {d e : ℕ} (hc : P.parts.Common d 0) (hq : q ≤ P.clock (p+e) 0)
    {f : ℝ → ℝ} (hf : (P.level p).Names f) :
    Stable (exchange (evenOrder n) x) f (base (P.level p).width) q
      (fraction D δ σ (e+d) * P.mesh p) := by
  intro y hy
  let U := P.level (p+e+d)
  have hy' : y ∈ base x := by rwa [base,P.norm.2]
  obtain ⟨J,u,hu,ht⟩ := U.path.reach (even_valid _) U.cut hy'
  refine ⟨U.floorSet J u,U.floor_meas hu,?_,?_⟩
  · rw [U.mass P.norm hu]
    have he := P.width_lower p (e+d) J
    rw [← Nat.add_assoc] at he
    exact he
  intro l hl z hz
  obtain ⟨I,v,hv,hy,hz⟩ := P.follows hc (Nat.le_add_right p e) (hl.trans hq) hu ht hz
  refine ⟨hf _ _ hv _ hz _ hy,?_⟩
  intro hm
  have he := (P.level p).bottom_only hv hy hm
  subst v
  exact (P.level p).bottom_in I hz

end PMix.Reversal.Chain
