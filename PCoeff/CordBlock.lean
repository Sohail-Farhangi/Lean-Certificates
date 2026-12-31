module

public import PCoeff.CordPath
public import PCoeff.PortsCycle

/-! # Detecting adjacent letters and consecutive blocks -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

namespace Cord
variable {g h m n : Fin k} {D E W A₁ A₂ : List (Fin k)}
variable {d₀ d₁ : Fin k → Fin k → Prop}


theorem nextOf (hn : (A++i::j::B).Nodup) : After (A++i::j::B) i j := by
  intro x
  rw [suffix_position hn,← List.singleton_append (x:=i),← List.append_assoc]
  rw [← List.singleton_append (x:=i),← List.append_assoc] at hn
  rw [suffix_position hn]
  simp [spanLen]

theorem adjacent (hn : (A++i::B).Nodup) (hf : ∀ a, a ∈ A++i::B)
    (h : After (A++i::B) i j) : ∃ W, B = j::W := by
  cases B with
  | nil => exact (Defect.Riding.Ports.no_next hn hf ⟨A,rfl⟩ h).elim
  | cons m D =>
    have hh := (h (fun _ ↦ 1)).trans (nextOf hn (fun _ ↦ 1)).symm
    have he : j = m := by
      refine piece_unique (x:=fun _ ↦ 1) (t:=position (A++i::m::D) (fun _ ↦ (1:ℝ)) j) (fun _ ↦ one_pos)
        ?_ ?_ (hf j) (hf m)
      · exact ⟨le_rfl,lt_add_of_pos_right _ one_pos⟩
      · rw [piece,hh]
        exact ⟨le_rfl,lt_add_of_pos_right _ one_pos⟩
    exact ⟨D,by rw [he]⟩

theorem Path.through (h : Path (After W) i U j) (hn : W.Nodup)
    (hf : ∀ a, a ∈ W) (he : W = A++i::B) : ∃ D, W = A++U++j::D := by
  induction h generalizing A B with
  | stop => exact ⟨B,by simpa using he⟩
  | @step i m j U h _ ih =>
    subst W
    obtain ⟨D,rfl⟩ := adjacent hn hf h
    obtain ⟨E,he⟩ := ih (A:=A++[i]) (B:=D) (by simp)
    exact ⟨E,by simpa using he⟩

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
