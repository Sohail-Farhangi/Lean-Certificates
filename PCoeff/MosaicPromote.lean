module

public import PCoeff.MosaicRotation

/-! # A promotion word for every prescribed small letter -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}


theorem sweep_exists (h : Rail p w) (ht : p.top = U++i::(L++[w]))
    (hb : p.bottom = B++[i]) : ∃ l, Sweep p w i L l := by
  have hn := h.ok.1
  rw [ht] at hn
  have hu : i ∉ U := fun h ↦ hn.disjoint h List.mem_cons_self
  have hw := (List.nodup_cons.mp (List.nodup_append'.mp hn).2.1).1
  have hr : i ∉ (L++[w]).reverse := by simpa only [List.mem_reverse] using hw
  have hh : Walk p (arrows .bottom i (L++[w]).reverse) p := by
    have he : p = orient .bottom (B++[i]) (U++i::(L++[w])) := by
      cases p; exact congrArg₂ Rows.mk ht hb
    rw [he]
    simpa [orient,List.append_assoc] using
      walk_run .bottom i B U [] (L++[w]).reverse hu (by simp) hr
  refine ⟨_,h,⟨_,ht⟩,⟨_,hb⟩,hh,fun x ↦ ?_⟩
  rw [run_apply _ hr,show spanLen (L++[w]).reverse x = spanLen (L++[w]) x by simp [spanLen,add_comm]]

theorem promote (h : Rail p w) (ht : p.top = (U++i::L)++[w]) :
    ∃ l, Promote p w i L l := by
  obtain ⟨B,hb⟩ := h.bottom
  have hn := h.ok.1
  rw [ht,List.append_assoc,List.cons_append] at hn
  have hi := (List.nodup_cons.mp (List.nodup_append'.mp hn).2.1).1
  have hiw : i ≠ w := fun he ↦ hi (by simp [he])
  have hi' := (h.ok.2.2 i).2
  rw [hb] at hi'
  obtain ⟨B,V,rfl⟩ := List.append_of_mem ((List.mem_cons.mp hi').resolve_left hiw)
  obtain ⟨u,r,h₁,h₂⟩ := rotation h ht hb
  have ht' := h₁.same.symm.trans (ht.trans (show (U++i::L)++[w] = U++i::(L++[w])
    by simp))
  obtain ⟨b,hs⟩ := sweep_exists h₁.right ht'
    (B := w::(V++B)) (by rfl)
  exact ⟨_,_,u,b,r,h₁,hs,h₂,rfl⟩

theorem Promote.walk (h : Promote p w i L l) : Walk p l p := by
  obtain ⟨_,_,_,_,ha,hb,hc,rfl⟩ := h
  exact (ha.walk.append hb.walk).append hc.walk

end Mosaic

end PMix.Fixed
