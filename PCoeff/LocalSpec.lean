module

public import PCoeff.LocalPortable
public import PCoeff.GroupingSignFamily
public import PCoeff.BoostCount

/-! # A unified certificate for all ordinary finite subwords -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed.LocalTest

open PMix.Tree PMix.Window Real Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {P : Dictionary ι}
  {E F : ℕ → List ι → Prop}

open Matrix PMix.Wedge
open scoped Matrix
variable {k : ℕ} {A : ι → Square k} {δ : ℝ} {x y : Row k}

open PMix.Fixed.Boost PMix.Window.Mixed

structure Spec (A : ι → Square k) where
  test : Settings A
  lag : ℕ
  bad : ℕ → List ι → Prop
  detects : Detects test lag bad
  c : ℝ
  pos : 0 < c

def Spec.clear (S : Spec A) (n : ℕ) (w : List ι) :=
  ¬ S.bad n w ∧ ¬ signFailure A S.c n w

theorem spec (P : Dictionary ι) (h : Wide A δ) (hg : ∀ i, LatticeAction (A i))
    (he : ∀ i a b, 1 ≤ A i a b) :
    ∃ S : Spec A, Scarce P (fun n w ↦ ¬ S.clear n w) := by
  have : NeZero k := ⟨by have := h.dim; omega⟩
  obtain ⟨d,hq,hv⟩ := qualify P id h.growth h hg he (h := 1) (fun _ ↦ le_rfl) primitive_one
  obtain ⟨T,ht⟩ := stationary hq
  obtain ⟨r,E,hr,hd⟩ := portable (A := A) hv T hq.dir ht
  obtain ⟨c,hc,hs⟩ := Active.sign_rare (A := A) hv
  refine ⟨⟨T,r,E,hd,c,hc⟩,(RareTest.union hr hs).weaken ?_⟩
  intro u n w hn
  exact or_iff_not_imp_left.mpr fun hm ↦ Classical.byContradiction fun hf ↦ hn ⟨hm,hf⟩

end PMix.Fixed.LocalTest
