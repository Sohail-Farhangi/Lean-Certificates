module

public import PCoeff.CordSuffix

/-! # An enlarged path through the inserted bottom tail -/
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


theorem viaTip (hp : p.Valid) (hq : q.Valid) (hb : p.bottom = pivotRow w B (A++[j]) D)
    (ht : q.top = pivotRow w B D (A++[j])) (he : After p.bottom w n) :
    Path (Along q) w (w::D) n := by
  have hb' : p.bottom = B++w::((A++[j])++D) := hb
  obtain ⟨V,hv⟩ := adjacent (A:=B) (i:=w) (j:=n) (B:=(A++[j])++D)
    (hb' ▸ hp.2.1) (fun a ↦ hb' ▸ (hp.2.2 a).2) (hb' ▸ he)
  obtain ⟨E,hh⟩ : ∃ E, A++[j] = n::E := by
    cases h : A++[j] with
    | nil => simp at h
    | cons m E =>
      rw [h,List.cons_append] at hv
      exact ⟨E,by rw [(List.cons.inj hv).1]⟩
  have hs : q.top = B++(w::D)++n::E := by simp [ht,pivotRow,hh]
  exact (segment hs hq.1).change fun _ _ _ ↦ Or.inl

theorem viaWrap (hq : q.Valid) (hb : p.bottom = pivotRow w B (A++[j]) D)
    (ht : q.top = pivotRow w B D (A++[j])) (he : q.bottom = p.top)
    (hn : D ≠ []) (ho : Terminal p.bottom o) (ha : After p.top o n) :
    Path (Along q) w (w::D) n := by
  have hh : p.bottom = (B++[w]++A++[j])++D := by simp [hb,pivotRow]
  obtain ⟨V,rfl⟩ := takeLast (A:=B++[w]++A++[j]) (w:=o) (hh ▸ ho) hn
  have hs : q.top = B++(w::V)++o::(A++[j]) := by simp [ht,pivotRow]
  exact ((segment hs hq.1).change (d₁:=Along q) fun _ _ _ ↦ Or.inl).join
    (.step (.inr (he.symm ▸ ha)) (.stop _))

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
