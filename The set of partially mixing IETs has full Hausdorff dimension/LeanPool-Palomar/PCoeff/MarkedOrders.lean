module

public import PCoeff.MakeCut
public import PCoeff.InitialOrder
public import PCoeff.FromNecessary

/-! # A finite cover by orders with marked standard sections -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}


theorem relevant_nonempty (hk : 4 ≤ k) : Nonempty {π : Equiv.Perm (Fin k) // Relevant π} := by
  have he := (PMix.theoremA k hk false).2
  rw [dimension_eq] at he
  have ht : (0:ℝ≥0∞) < ↑(k-1 : ℕ) := by exact_mod_cast (show 0 < k-1 by omega)
  rw [← he] at ht
  obtain ⟨π,hπ⟩ := lt_iSup_iff.mp ht
  have hx : (lengths π false hasPM).Nonempty := by
    by_contra hx
    rw [Set.not_nonempty_iff_eq_empty.mp hx,dimH_empty] at hπ
    exact lt_irrefl _ hπ
  obtain ⟨x,hx,_,hm⟩ := hx
  exact ⟨⟨π,x,hx,hm⟩⟩

structure Mark (k : ℕ) where
  row : Rows (Fin k)
  L : List (Arrow (Fin k))
  R : List (Arrow (Fin k))
  standard : Suspend.Standard row
  cut : Return.Cut row L R
  clean : PMix.Marker.Clean (L++R)

theorem mark_exists (hk : 2 ≤ k) (π : Equiv.Perm (Fin k)) (h : Relevant π) :
    ∃ m : Mark k, Reach m.row (initial π) := by
  obtain ⟨r,hr,he⟩ := representative π hk h
  obtain ⟨L,R,c,d⟩ := cut_exists hk hr
  exact ⟨⟨r,L,R,hr,c,d⟩,he⟩

def Mark.orders (m : Mark k) : Orders k := {π | Reach m.row (initial π)}

theorem Mark.presents (m : Mark k) : Return.presents m.orders m.row :=
  fun π h ↦ ⟨_,h,initial_iet π⟩

abbrev Index (k : ℕ) := {π : Equiv.Perm (Fin k) // Relevant π}

def mark (hk : 4 ≤ k) (i : Index k) : Mark k :=
  Classical.choose (mark_exists (by omega : 2 ≤ k) i.val i.property)

theorem mark_mem (hk : 4 ≤ k) (i : Index k) : i.val ∈ (mark hk i).orders :=
  Classical.choose_spec (mark_exists (by omega : 2 ≤ k) i.val i.property)

open scoped Classical
def partition (hk : 4 ≤ k) : Partition k where
  index := Index k
  finite := inferInstance
  inhabited := relevant_nonempty hk
  cls i := (mark hk i).orders
  cover π h := ⟨⟨π,h⟩,mark_mem hk ⟨π,h⟩⟩

end Order

end PMix.Fixed
