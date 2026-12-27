module
public import Revision.AWNear

/-! At each move the pivot disappears. Every descendant agrees with its parent one level closer than the pivot. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Weight Degree Clock
open scoped ComplexConjugate
namespace Walsh
variable {F G : Set Col} {p q a : Col} {d : ℕ}

def Next (F : Set Col) (p : Col) (G : Set Col) :=
  ∀ q ∈ G, ∃ a ∈ F, a ≠ p ∧ ∀ n, Near (n+1) a p → Near n q (push a)

def Apart (d : ℕ) (F : Set Col) := ∀ q ∈ F, ∀ a ∈ F, Near d q a

def Cover (d : ℕ) (F : Set Col) (l : List Col) :=
  ∀ a ∈ F, ∃ q ∈ l, Near d a q

def focus (d : ℕ) (F : Set Col) (p : Col) := {a ∈ F | Near d a p}

theorem Next.cover (h : Next F p G) (hh : Apart (d+1) F) (hp : p ∈ F)
    {l : List Col} (hc : Cover d F l) : Cover d G (l.map push) := by
  intro x hx
  obtain ⟨y,hy,_,h'⟩ := h x hx
  obtain ⟨a,ha,he⟩ := hc _ hy
  exact ⟨push a,List.mem_map.mpr ⟨_,ha,rfl⟩,(h' d (hh y hy p hp)).trans he.push⟩

theorem Next.focused (h : Next F p G) (hh : Apart (d+1) F) (hp : p ∈ F) (a : Col) :
    Next (focus d F a) p (focus d G (push a)) := by
  rintro x ⟨hx,hn⟩
  obtain ⟨y,hy,hy',h'⟩ := h x hx
  exact ⟨y,⟨hy,pull ((h' d (hh _ hy _ hp)).symm.trans hn)⟩,hy',h'⟩

theorem self_cover (d : ℕ) (hf : F.Finite) : Cover d F hf.toFinset.toList :=
  fun a ha => ⟨a,Finset.mem_toList.mpr (hf.mem_toFinset.mpr ha),Near.refl _ _⟩

theorem focus_hit {l : List Col} (hc : Cover d F (a::l))
    (hn : ¬ Cover d F l) : (focus d F a).Nonempty := by
  by_contra hx
  apply hn
  intro q hq
  obtain ⟨y,hy,hy'⟩ := hc q hq
  rcases List.mem_cons.mp hy with rfl | hy
  · exact (hx ⟨q,hq,hy'⟩).elim
  exact ⟨y,hy,hy'⟩

end Walsh

end Katznelson.Lifting.Averaging
end
