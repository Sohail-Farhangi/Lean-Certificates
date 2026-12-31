module

public import PCoeff.CordShallow
public import PCoeff.CordPut

/-! # Closing a bottom passage that tries to wrap across the top tip -/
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

open Defect.Riding Defect.Riding.Ports


theorem untilLast (hn : W.Nodup) (hh : W = A++j::V)
    (ht : Terminal W o) : ∃ D, j::V = D++[o] ∧ Path (After W) j D o := by
  obtain ⟨D,hd⟩ := takeLast (A:=A) (B:=j::V) (w:=o) (hh ▸ ht) (by simp)
  refine ⟨D,hd,?_⟩
  cases D with
  | nil =>
    rw [(List.cons.inj hd).1]
    exact .stop _
  | cons m D =>
    have h' := (List.cons.inj hd).1
    subst m
    exact segment (A:=A) (B:=[]) (by rw [hh,hd,List.append_assoc]) hn

theorem noWrap (hs : Solitary p) (L : End p w B (D++j::E))
    (ht : Terminal p.bottom o) (ha : After p.top o n) (hv : U.Perm D)
    (h : Path (Along p) n U j) : False := by
  have hb : p.bottom = (B++[w]++D)++j::E := by simp [L.bottom]
  obtain ⟨V,he,hh⟩ := untilLast L.valid.2.1 hb ht
  refine noLoop hs L (U:=o::(U++V)) ?_ (by simp)
    (.step (.inl ha) (h.join (hh.change fun _ _ _ ↦ Or.inr)))
  rw [he,← List.append_assoc]
  exact (List.perm_append_comm (l₁:=[o]) (l₂:=U++V)).trans ((hv.append_right V).append_right [o])

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
