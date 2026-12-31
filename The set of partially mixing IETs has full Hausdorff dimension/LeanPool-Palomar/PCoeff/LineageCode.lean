module

public import PCoeff.LineageRoute

/-! # Agreement of grouped routes with the ungrouped coding -/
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
variable (U : Atlas n)


variable (ω : ℕ → Fin U.m)
open PMix.Fixed.Radial PMix.Fixed.Radial.Upper

def symbols := U.label ∘ ω
def tape := flatten (U.symbols ω)
def index (b : ℕ) := (concat (U.symbols ω) b).length
def atWidth (b : ℕ) := atStage U.ch.cut (U.tape ω) (U.index ω b)
def parameter := U.init.startAt (U.ch.cut.br.code (U.tape ω))

theorem spells (b : ℕ) : U.path (word ω b) =
    Rauzy.expand (concat (U.symbols ω) b) := by
  induction b with
  | zero => simp [Tree.word,path,concat,Rauzy.expand]
  | succ b ih =>
    simp only [Tree.word,path,concat,List.range_succ,List.flatMap_append,
      List.flatMap_singleton,Rauzy.expand] at *
    rw [ih]
    rfl

theorem route_code (b : ℕ) :
    U.path (word ω b) = spell (tail (U.tape ω) 0 (U.index ω b)) := by
  rw [U.spells,writes (U.symbols ω) b,flat_word,spell]
  congr 2
  funext i
  simp [tail,flat,tape]

theorem at_mem (b : ℕ) : U.atWidth ω b ∈ slice U.ch.R :=
  (code_travel U.ch.cut (U.tape ω)).1 _

theorem normalized_tail (b : ℕ) : Normalized (U.atWidth ω b) :=
  slice_normal U.ch.cut (U.at_mem ω b)

theorem route_parameter (b : ℕ) :
    U.parameter ω = project (product ℝ (U.route ω b)) (U.atWidth ω b) := by
  have ht := (code_travel U.ch.cut (U.tape ω)).read U.ch.cut 0 (U.index ω b)
  rw [Nat.zero_add,code_zero,← U.route_code] at ht
  rw [route,product_append,← (U.path_walk _).positiveColumns.compose (U.at_mem ω b).2]
  exact congrArg U.init.startAt ht.symm

theorem normalized : Normalized (U.parameter ω) :=
  U.init.normalized (slice_normal U.ch.cut (U.ch.cut.br.code_mem_base _))

end Atlas

end PMix.Lineage
