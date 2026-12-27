module
public import Revision.XKZTrack
public import Revision.XKZMargin

/-! Each finite obstruction has bounded support, all its edges are multiples
of p, and every colouring with K colours produces a forbidden difference. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence.Kriz
open Finset
open Filter Topology Function
open TopologicalSpace

open Hamming
variable {p B : ℤ} {m d : ℕ}

def Ruins (E : Finset ℤ) (K : ℕ) :=
  ∀ c : ℤ → Fin K, ∃ x y : ℤ, y-x ∈ E ∧ c x = c y

open Classical in
def edges (p B : ℤ) (m d : ℕ) : Finset ℤ :=
  (univ.filter (fun z : Word m 2 × Word m 2 => arc 1 d z.1 z.2)).image
    (fun z => addr p B z.2 - addr p B z.1)

theorem entry (n : ℤ) : n ∈ edges p B m d ↔
    ∃ u v : Word m 2, arc 1 d u v ∧ addr p B v - addr p B u = n := by
  classical
  simp [edges]

theorem ruin {K : ℕ} (hK : 2 ≤ K) (hd : 3*K ≤ d) (hm : d < m) :
    Ruins (edges p B m d) K := by
  intro c
  obtain ⟨u,v,_,h,e⟩ := (uniform_exception (p:=2) hK one_ne_zero
    (show 3*(K*(2-1))/2 ≤ d by omega) hm).2 (fun u => c (addr p B u))
  exact ⟨_,_,(entry _).mpr ⟨u,v,h,rfl⟩,e⟩

theorem divided {n : ℤ} (h : n ∈ edges p B m d) : p ∣ n := by
  obtain ⟨u,v,_,rfl⟩ := (entry _).mp h
  exact dvd_sub (low_dvd _ _) (low_dvd _ _)

def Cyclic (p : ℤ) (f : ℤ → ZMod 2) :=
  ∀ (x a : ℤ), p ∣ a → f (x+a) = f x

def Switch (s : Finset ℤ) (D : Finset ℤ) (f : ℤ → ZMod 2) :=
  ∀ x ∈ s, ∀ a ∈ D, f (x+a) = f x + 1

end Katznelson.Correspondence.Kriz
end
