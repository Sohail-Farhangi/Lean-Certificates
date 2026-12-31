module

public import PCoeff.BedClassify
public import PCoeff.BedPersist
public import PCoeff.PlantExpand
public import PCoeff.PlantStock

/-! # Interpreting a schedule as a tape of actual bundles -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure PMix.Tree
open scoped Classical
namespace Plant
variable {α ι : Type} [Fintype ι] {G : Gauge α} {p ε : ℝ} {n : ℕ}

open Site Charts
variable (F : Free G p ι) (S : ℕ → Option (Bundle α))


def Free.item (i : ι) : Bundle α := ⟨F.len,F.pos,F.word i⟩

def builds (ω : ℕ → ι) (j : ℕ) := (S j).getD (F.item (ω j))

theorem expands (ω : ℕ → ι) (j : ℕ) :
    collect (sites F S j) (choices F S ω j) = builds F S ω j := by
  unfold builds choices sites
  cases S j <;> rfl

def concat (W : ℕ → Bundle α) (n : ℕ) :=
  (List.range n).flatMap (fun j ↦ List.ofFn (W j).word)

theorem build_chain (ω : ℕ → ι) (n : ℕ) :
    concat (builds F S ω) n = chain (sites F S) (choices F S ω) n := by
  unfold concat chain
  apply congrArg (fun g ↦ List.flatMap g (List.range n))
  funext j
  exact congrArg (fun w : Bundle α ↦ List.ofFn w.word) (expands F S ω j).symm

theorem build_eq (ω : ℕ → ι) (n : ℕ) :
    concat (builds F S ω) n = word (expand F S ω) (concat (builds F S ω) n).length := by
  rw [build_chain,← chain_eq,List.length_ofFn]
  exact begin_eq _ _ _

end Plant


end Radial

end PMix.Fixed
