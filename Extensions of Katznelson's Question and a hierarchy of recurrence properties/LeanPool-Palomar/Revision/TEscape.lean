module
public import Revision.TDense
public import Katznelson.GateTurn

/-! A concrete final translation, with a whole neighborhood missing the same open set. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


variable {n : ℕ}

def stop : Token := Finsupp.single (0,0) 1

theorem nontrivial : sign stop ≠ 1 := by
  intro h
  have hh : (pivot 2).1 = 1 := by
    have hk := congrArg Prod.fst (congrFun h (0,0))
    simpa [sign,stop] using hk
  change centre 2 = 1 at hh
  have ht := act (1 : SU 2) 0 0
  rw [hh,one_mul,Palette.half] at ht
  change (1 : Mat 2) 0 0 = -1 * (1 : Mat 2) 0 0 at ht
  norm_num at ht

theorem escapes (i : Fin n) :
    ∃ U : Set (X n), IsOpen U ∧ U.Nonempty ∧
      ∃ V ∈ 𝓝 (J i stop), ∀ g ∈ V, ∀ x ∈ U, g.home x ∉ U := by
  let x : X n := (0,1)
  have h : (J i stop).home x ≠ x := by
    intro h
    have hh := congrArg (fun p : X n => p.2 i) h
    exact nontrivial (by simpa [J,key,x] using hh)
  obtain ⟨W,U,hW,hU,hw,hu,hd⟩ := t2_separation h
  have hc : Continuous (fun p : Motion (X n) × X n => p.1.home p.2) :=
    eval_cont continuous_fst continuous_snd
  obtain ⟨A,B,ha,hb,ha',hb',hh⟩ := isOpen_prod_iff.mp (hW.preimage hc)
    (J i stop) x hw
  exact ⟨U ∩ B,hU.inter hb,⟨x,hu,hb'⟩,A,ha.mem_nhds ha',
    fun g hg y hy hz => Set.disjoint_left.mp hd (hh (show (g,y) ∈ A ×ˢ B from ⟨hg,hy.2⟩)) hz.1⟩

end Katznelson.Stack
end
