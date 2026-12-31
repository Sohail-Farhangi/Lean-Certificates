module

public import PCoeff.CordLoop
public import PCoeff.PortsShallow

/-! # Excluding the lower loop without an injectivity hypothesis -/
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


open Defect.Riding

theorem perm_of (hv : vector U = vector V) : U.Perm V := by
  apply List.perm_iff_count.mpr
  intro i
  have hc (W : List (Fin k)) : vector W i = (W.count i : ℝ) := by
    induction W with
    | nil => simp [vector,Rauzy.visits]
    | cons j W ih =>
      rw [cons_vector,vector_one,Pi.add_apply,ih]
      by_cases he : i = j
      · subst j
        simp [add_comm]
      simp [Ne.symm he]
  exact Nat.cast_injective (R:=ℝ) ((hc U).symm.trans ((congrFun hv i).trans (hc V)))

theorem route (h : Sail p z i a U j) (ht : Terminal p.top w)
    (hw : w ∉ U) : Path (Along p) i U j := by
  induction h with
  | stay => exact .stop _
  | @step i m j r U hn _ ih =>
    rw [List.mem_cons,not_or] at hw
    refine .step ?_ (ih hw.2)
    rcases hn with ⟨_,hb⟩|⟨_,hv|⟨hi,_⟩⟩
    · exact Or.inr hb
    · exact Or.inl hv
    exact (hw.1 (Ports.last_unique ht hi)).elim

theorem shallow (hs : Solitary p) (L : End p w B C) (hn : C ≠ [])
    (hh : Barrier.Bot p z w j C a) : 0 ≤ a + height p z w := by
  by_contra he
  rw [Barrier.Bot,ite_eq_right he] at hh
  obtain ⟨U,hU,hu⟩ := hh
  have hp := perm_of hu
  exact noLoop hs L hp (fun h ↦ hn (List.Perm.nil_eq (h ▸ hp)).symm)
    (route hU L.top (fun h ↦ clear L (hp.mem_iff.mp h)))

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
