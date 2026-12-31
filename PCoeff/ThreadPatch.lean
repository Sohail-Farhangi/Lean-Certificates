module

public import PCoeff.LocalLaws
public import PCoeff.PlantPatch

/-! # Reading either ray from an arbitrary seam -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial.Plant LocalTest
variable {α ι : Type} {f : ι → Bundle α} {Y : ℤ → Bundle α}
  {ω : ℕ → ι} {i : ℤ} {m : ℕ} {b : Bool}

def index (b : Bool) (i : ℤ) (j : ℕ) := if b then i-j-1 else i+j

def Along (Y : ℤ → Bundle α) (f : ι → Bundle α) (i : ℤ) (b : Bool) (ω : ℕ → ι) :=
  ∀ j : ℕ, Y (index b i j) = f (ω j)

def beginAt (b : Bool) (i : ℤ) (m : ℕ) := if b then i-m else i

theorem Along.patch_read (h : Along Y f i b ω) (m : ℕ) :
    patch Y (beginAt b i m) m =
      (readWord b (word ω m)).flatMap (fun j ↦ List.ofFn (f j).word) := by
  cases b
  · simp only [beginAt,readWord,Bool.false_eq_true,ite_false]
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [patch_add,patch_one,word,List.flatMap_append,ih,show Y (i+m) = _ from h m]
      simp
  · simp only [beginAt,readWord,ite_true]
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show i-((m+1:ℕ):ℤ) = i-m-1 by omega]
      have he := patch_add Y (i-m-1) 1 m
      rw [Nat.add_comm 1 m,Nat.cast_one,sub_add_cancel,patch_one,ih,
        show Y (i-m-1) = _ from h m] at he
      rw [he,word,List.reverse_append,List.flatMap_append]
      simp

end Thread

end PMix.Fixed
