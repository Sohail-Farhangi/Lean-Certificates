module
public import IET.ChartLink
public import IET.LocalSpace

/-! # Keeping finite Rauzy instructions in the limit -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Chart
noncomputable section
open scoped Classical
open Compress Step
variable {T : ℝ → ℝ} {ι : Type} [Fintype ι]
    {L P : Layout ι} {C : Base} {r : ι → ℝ}

open IET.Boundary Mixing
variable {σ : Measure Frequency} {m c : ℝ}


variable {N : ℕ}


variable {ht : IntervalModel 0 1 uniform T} {f : Lp ℂ 2 uniform}

abbrev vectorLaw (ht : IntervalModel 0 1 uniform T) (f : Lp ℂ 2 uniform) :=
  dualVectorSpectralMeasure (action ht.unitary) f

theorem initial_family (hl : Live ht.preserves f) (hn : ‖f‖ = 1)
    (hm : Minimal T L r) :
    ∃ m c : ℝ, 0 < m ∧ 0 < c ∧ c = m / Fintype.card ι ∧
      Nonempty (State T ι (vectorLaw ht f) m c) := by
  have hcard := hm.two hl
  have hpos : 0 < Fintype.card ι := by omega
  have := Fintype.card_pos_iff.mp hpos
  let m := ∑ i, L.w i * r i
  have hm' : 0 < m := Finset.sum_pos (fun i _ => mul_pos (L.pos i) (hm.pos i))
    Finset.univ_nonempty
  refine ⟨m,m / Fintype.card ι,hm',div_pos hm' (by positivity),rfl,?_⟩
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image r Finset.univ_nonempty
  obtain ⟨_,hN⟩ := uniform_acceleration ht hl ι m (hm.pos j)
  obtain ⟨i,hi⟩ := heavy L r
  obtain ⟨Q,D,I,n,hI,_,hu,ha⟩ := hN L r hm rfl (fun k => hj k (Finset.mem_univ k)) i
  have hq := I.minimal hm rfl
  obtain ⟨ν,hν⟩ := Realized.hasLaw hl hn hq.realized hq.pos
  exact ⟨Q,I.roof r,ν,hq,hI.balanced.volume _,fun k => hi.trans (I.target_lower hm.pos hu ha k),hν⟩

abbrev relation (T : ℝ → ℝ) (ι : Type) [Fintype ι] (σ : Measure Frequency)
    (m c : ℝ) (N : ℕ) : State T ι σ m c → Label ι N → State T ι σ m c → Prop := Link

abbrev PathSpace (T : ℝ → ℝ) (ι : Type) [Fintype ι] (σ : Measure Frequency)
    (m c : ℝ) (N : ℕ) := Orbit (marked (relation T ι σ m c N))

theorem ergodic_paths (hl : Live ht.preserves f) (hn : ‖f‖ = 1) (hm : Minimal T L r) :
    ∃ (m c : ℝ) (N : ℕ), 0 < m ∧ 0 < c ∧ c = m / Fintype.card ι ∧
      ∃ μ : Measure (PathSpace T ι (vectorLaw ht f) m c N),
        Ergodic (Orbit.shift (marked (relation T ι (vectorLaw ht f) m c N))) μ ∧
          IsProbabilityMeasure μ := by
  obtain ⟨m,c,hp,hc,hmc,hX⟩ := initial_family hl hn hm
  have : Fact (0 < c) := ⟨hc⟩
  obtain ⟨N,hN⟩ := successor ht hl ι (vectorLaw ht f) m hc hmc
  exact ⟨m,c,N,hp,hc,hmc,
    marked.ergodic (relation T ι (vectorLaw ht f) m c N) (Link.closed ht hl) hN⟩

end
end IET.Chart
