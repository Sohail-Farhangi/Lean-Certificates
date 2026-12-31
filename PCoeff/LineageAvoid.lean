module

public import PCoeff.LineageViews
public import PCoeff.SpotBound
public import PCoeff.SpotFree

/-! # A uniform alignment bound from avoidance of the bilateral window -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix
open PMix.Fixed.Peak PMix.Fixed.Clock PMix.Fixed.Radial.Plant PMix.Fixed.Return
open scoped Matrix
variable {n : ℕ}

namespace Atlas
open PMix.Fixed PMix.Fixed.Fabric
variable {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}
namespace Admitted
variable (A : U.Admitted ω D δ)


open PMix.Fixed.Return PMix.Fixed.Defect
variable {a : ℝ}

def Avoids (a : ℝ) := ∀ u : U.states ω, ∃ ξ : Tape.Path (Gaps U.ch.row U.ch.L U.ch.R),
    A.X u = U.ch.spot ξ 0 ∧ ∀ i, ¬ (window U.ch.cut U.ch.standard
      (test U.ch.row U.ch.L U.ch.R) a).hit ξ i

theorem change_width (u : U.states ω) :
    ∃ s, Route (A.Frame u) (A.X u).sheet s 1 := by
  obtain ⟨s,hs,he⟩ := A.front u
  have hp := zero_lt_one.trans_le hs
  refine ⟨s,hp,one_pos,[],Walk.nil _,?_,?_⟩
  · exact (Walk.nil U.ch.row).width_iff.mpr
      ⟨fun i ↦ mul_pos hp ((A.X u).sheet.pos i),by rw [product,List.map_nil,List.prod_nil,one_mulVec]; exact he⟩
  rw [product,List.map_nil,List.prod_nil,one_mulVec,one_smul]
  rfl

theorem normal_law (u : U.states ω) : (A.Frame u).law = (A.Frame u).area := by
  have h := A.probability u
  have he := (A.Frame u).total_area
  rw [measure_univ] at he
  rw [Sheet.law,← he,inv_one,one_smul]

theorem bounded (hh : A.Avoids a) (ha : a < PMix.Fixed.Defect.Room.fine (n+2) U.ch.eps) :
    Depth.Bounded A a := by
  intro u t ht
  by_contra! hn
  have := (A.Frame u).std
  obtain ⟨s,hs⟩ := (A.Frame u).match_move (A.free u) ht.le
  have hm : 1-a < (A.Frame u).law.real ((A.Frame u).aligned t) := by
    rw [A.normal_law]
    exact hn
  have h := hm.trans_le (measureReal_mono hs)
  rw [measureReal_compl (Defect.measurable (A.Frame u).axes _ _),(A.Frame u).unit] at h
  obtain ⟨b,hb⟩ := A.change_width u
  have he : (A.X u).admits t a := by
    refine ⟨s/b,?_⟩
    rw [hb.error,one_mul,mul_div_cancel₀ _ hb.pos.ne']
    unfold Defect.error
    linarith only [h]
  obtain ⟨ξ,hξ,hno⟩ := hh u
  have hf := A.free u
  rw [hξ] at he hf
  obtain ⟨j,hj⟩ := U.ch.localize ξ (fun i ↦ (U.ch.spot_free ξ 0 i).mp hf) ha 0 ht he
  exact hno j hj

end Admitted

end Atlas

end PMix.Lineage
