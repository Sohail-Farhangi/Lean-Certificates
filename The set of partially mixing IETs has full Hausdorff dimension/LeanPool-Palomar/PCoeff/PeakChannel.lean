module

public import PCoeff.PeakCut
public import PCoeff.TourEquip
public import PCoeff.FlagCut
public import PCoeff.FlatExcept

/-! # Choosing width and suspension margins simultaneously on every full class -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
namespace Peak
open PMix.Fixed.Order Return PMix.Rauzy
open scoped Classical



structure Channeled (π : Equiv.Perm (Fin k)) extends Split π where
  label : Marks row
  eps : ℝ
  small : 0 < eps
  short : eps < (Speed.length L)⁻¹
  zone : Equipped row label.a label.b L R eps

theorem channel_exists (hk : 4 ≤ k) (h : Full π) : Nonempty (Channeled π) := by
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
  obtain ⟨l,v,D,hd,hw,hu⟩ := m.axis.equip (by omega)
  have : NeZero k := D.ne
  have hh := (eventually_lt_nhds (inv_pos.mpr (Speed.length_pos l))).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  obtain ⟨d,h₁,h₂,h₃⟩ := (hu.and (hh.and self_mem_nhdsWithin)).exists
  exact ⟨⟨⟨⟨r,l,v,hr,D,hd⟩,he,hb,hw⟩,m,d,h₃,h₂,h₁⟩⟩

end Peak

end PMix.Fixed
