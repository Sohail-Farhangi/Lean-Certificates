module

public import PCoeff.PrismChart
public import PCoeff.TwinChart
public import PCoeff.PrismReversal
public import PCoeff.PrismNonflat
public import PCoeff.AbsoluteChannel

/-! # A symmetric chart with a solitary underlying order -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}


open Peak Return

theorem twin_chart (hk : 4 ≤ k) (π : Equiv.Perm (Fin k)) (hr : Standard r)
    (he : Reach r (initial π)) (hn : ¬Flat r) :
    ∃ T : Shining π, T.row = r ∧ Peak.Symmetric T := by
  have hb := (flat_or_bent hr).resolve_left hn
  obtain ⟨m⟩ := marked hr hn
  obtain ⟨T,l,v,D,hd,hw,ht,hu⟩ := m.axis.light_both (by omega)
  have : NeZero k := D.ne
  have hh := (eventually_lt_nhds (inv_pos.mpr (Speed.length_pos l))).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  obtain ⟨d,h₁,h₂,h₃⟩ := (hu.and (hh.and self_mem_nhdsWithin)).exists
  have hx : m.A ≠ m.B := by
    intro e
    exact hn ⟨m.a,m.b,m.A,m.axis.1,m.axis.2.1,m.axis.2.2.1,by rw [e]; exact m.axis.2.2.2⟩
  have hz : Equipped r m.a m.b l v d := by
    refine ⟨h₁.1,?_⟩
    intro z hz
    obtain ⟨g,hg,h⟩ := h₁.2 z hz
    exact ⟨g,hg,h.1⟩
  let S : Channeled π := ⟨⟨⟨r,l,v,hr,D,hd⟩,he,hb,hw⟩,m,d,h₃,h₂,hz⟩
  obtain ⟨_,M⟩ := S.cut.margins.exists
  obtain ⟨_,L,H,hc⟩ := (test_cover S.cut M S.standard S.clean S.bent S.swept
    S.toMark.presents).exists
  exact ⟨⟨⟨S,_,L,H,hc⟩,T,m.axis.rank_four hx T,ht,hx⟩,rfl,h₁⟩

theorem twin_reverse {n : ℕ} (hk : 4 ≤ n+2) :
    ∃ T : Shining (Fin.revPerm (n := n+2)), Solitary T.row ∧ Peak.Symmetric T := by
  have h := Pairs.reversal hk
  obtain ⟨T,he,ht⟩ := twin_chart hk _ (mirror n) (reach_self _) ((h _ (reach_self _)).nonflat hk)
  exact ⟨T,he.symm ▸ h,ht⟩

end Prism
end PMix.Fixed
