module

public import PCoeff.AbsoluteLight
public import PCoeff.PeakReady

/-! # Full dimension orders admit positive return sections in absolute coordinates -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
namespace Peak
open PMix.Fixed.Order Return PMix.Rauzy
open scoped Classical



structure Shining (π : Equiv.Perm (Fin k)) extends Ready π where
  base : Absolute.Frame row
  four : 4 ≤ base.dim
  lit : base.Lit R
  unflat : label.A ≠ label.B

theorem shining_exists (hk : 4 ≤ k) (h : Full π) : Nonempty (Shining π) := by
  obtain ⟨⟨⟨r,A,J,hr,C,hc⟩,he,hb,hs⟩⟩ := split_exists hk h
  have hn : ¬Flat r := by
    intro hf
    have hh : lengths π false hasPM ⊆ exceptional r A J := by
      intro y hy
      exact flat_except C hr hf he hy.1 (by rw [initial_iet]; exact hy.2.2)
    obtain ⟨δ,hδ,hδ',hm⟩ := C.ex_dim
    have ht := (dimH_mono hh).trans hm
    rw [h] at ht
    have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hδ'.le),ENNReal.toReal_natCast] at hl
    change ambient k ≤ _ at hl
    linarith
  obtain ⟨m⟩ := marked hr hn
  obtain ⟨T,l,v,D,hd,hw,ht,hu⟩ := m.axis.light (by omega)
  have : NeZero k := D.ne
  have hh := (eventually_lt_nhds (inv_pos.mpr (Speed.length_pos l))).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  obtain ⟨d,h₁,h₂,h₃⟩ := (hu.and (hh.and self_mem_nhdsWithin)).exists
  have hx : m.A ≠ m.B := by
    intro e
    exact hn ⟨m.a,m.b,m.A,m.axis.1,m.axis.2.1,m.axis.2.2.1,by rw [e]; exact m.axis.2.2.2⟩
  let S : Channeled π := ⟨⟨⟨r,l,v,hr,D,hd⟩,he,hb,hw⟩,m,d,h₃,h₂,h₁⟩
  obtain ⟨_,M⟩ := S.cut.margins.exists
  obtain ⟨_,L,H,hc⟩ := (test_cover S.cut M S.standard S.clean S.bent S.swept
    S.toMark.presents).exists
  exact ⟨⟨⟨S,_,L,H,hc⟩,T,m.axis.rank_four hx T,ht,hx⟩⟩

end Peak

end PMix.Fixed
