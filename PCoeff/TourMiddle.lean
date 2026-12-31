module

public import PCoeff.TourBottom

/-! # A moving winner supplies the remaining transvections -/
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

open Matrix Finset
open scoped Matrix
variable {j : Fin k} {v : List (Arrow (Fin k))}

open PMix.Fixed.Edge Suspend

variable (h : Axis p a b A B)

open PMix.Wedge Absolute.Frame
variable {m : ℕ} {t : ℝ}


theorem middle_ray (hp : p.Valid) (ht : p.top = A++[a])
    (hb : p.bottom = a::(B++i::V)) (hi : i ∈ A) (m : ℕ) :
    ∃ l, Walk p l p ∧ product ℝ l = bend (form p) (axis i) m *
      product ℝ (arrows .top a (B++i::V).reverse) := by
  obtain ⟨U,W,rfl⟩ := List.append_of_mem hi
  let q : Rows (Fin k) := ⟨(U++i::W)++[a],a::((V++B)++[i])⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := expose hp ht hb
  have hn := hp.1
  rw [ht,List.append_assoc,List.cons_append] at hn
  have hl := (List.nodup_append'.mp hn).2.1
  have hu : i ∉ U := fun h ↦ hn.disjoint h List.mem_cons_self
  have hw := (List.nodup_cons.mp hl).1
  have hr : i ∉ (W++[a]).reverse := by simpa only [List.mem_reverse] using hw
  have hh : Walk q (arrows .bottom i (W++[a]).reverse) q := by
    simpa [q,orient,List.append_assoc] using
      walk_run .bottom i (a::(V++B)) U [] (W++[a]).reverse hu (by simp) hr
  obtain ⟨v,hv⟩ := powers (A:=W++[a]) hh hw m
  have he := bottom_shear (p:=q) (A:=U) (V:=W++[a]) (B:=a::(V++B))
    (h₁.valid hp) (by simp [q,List.append_assoc]) rfl hv
  have hn' := hp.2.1
  rw [hb] at hn'
  have ht' := (List.nodup_append'.mp (List.nodup_cons.mp hn').2).2.1
  have hz : product ℝ (arrows .top a V.reverse) *ᵥ axis i = axis i := by
    rw [← atom_axis,run_apply _ h₃,coef (List.nodup_reverse.mpr (List.nodup_cons.mp ht').2)]
    simp [(List.nodup_cons.mp ht').1]
  refine ⟨_,(h₁.append hv.1).append h₂,?_⟩
  rw [product_append,product_append,he,bend_path hp h₁,hz,Matrix.mul_assoc,← product_append]
  simp [arrows]

end Order

end PMix.Fixed
