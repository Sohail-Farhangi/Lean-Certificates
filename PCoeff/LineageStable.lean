module

public import PCoeff.LineageTrails
public import PMix.TrailRead
public import PMix.TrailStable
public import PMix.TrailTimes

/-! # Exact readings and continuity along a fixed word -/
@[expose] public section
noncomputable section

section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Lineage
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {R₀ : Docket n} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

theorem Trail.sources (V : Stage R₀ x h σ) (H : 0 < total h)
    (a : Trail R₀.row (total h • V.width) (unitHeight h) p l q) :
    source R₀ x (total h) p = source R₀ x (total h) q := by
  induction a with
  | hit _ => rfl
  | @cross p l i q hi hy _ ih =>
    have he := V.source_return H (sub_nonneg.mpr hy) hi
    rw [add_sub_cancel] at he
    exact he.trans ih

theorem Stage.scan_trail (V : Stage R₀ x h σ) (hx : Normalized x) (H : 0 < total h)
    (a : Trail R₀.row (total h • V.width) (unitHeight h) p l q) :
    V.scan (source R₀ x (total h) p) = q := by
  rw [a.sources V H]
  exact (V.scan_source hx H a.ends).1

variable (C : Sheet (n+2))

theorem Trail.read (a : Trail C.row C.w C.r p l q) : C.read (C.put p.1 p.2) = q := by
  induction a with
  | hit h =>
    obtain ⟨i,hi,hy⟩ := h
    exact C.recover hi hy
  | @cross p l i q hi _ _ ih =>
    have he := C.floor.first_return hi (p.2-C.r i)
    rw [Fixed.Defect.height_roof,add_sub_cancel] at he
    rw [he]
    exact ih

end PMix.Lineage
end

section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Lineage
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {R₀ : Docket n} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

variable (C : Sheet (n+2))

variable {J : Type*} {F : Filter J} {W Rr : J → Row (n+2)} {Z : J → Plane} {i : Fin (n+2)}

include C in
theorem Trail.stable (a : Trail C.row C.w C.r p l q)
    (fw : Tendsto W F (𝓝 C.w)) (fr : Tendsto Rr F (𝓝 C.r))
    (fz : Tendsto Z F (𝓝 p)) (hu : p.1 ∉ C.field) (hv : p.2 ∉ C.field) :
    q.1 ∉ C.field ∧ q.2 - p.2 ∈ C.field ∧
    ∃ Q : J → Plane, Tendsto Q F (𝓝 q) ∧ ∀ᶠ j in F, Trail C.row (W j) (Rr j) (Z j) l (Q j) := by
  induction a generalizing Z with
  | hit h =>
    refine ⟨hu, by rw [sub_self]; exact C.field.zero_mem, Z,fz,?_⟩
    filter_upwards [fixed_domain C fw fr fz hu hv] with j hj
    exact .hit (hj.mpr h)
  | @cross p l i q hi hy _ ih =>
    have ⟨fh,kh⟩ := fixed_step C fw fz.fst_nhds hu hi
    have fi := tendsto_pi_nhds.mp fr i
    have kv : p.2 - C.r i ∉ C.field := fun h ↦ hv (by
      simpa only [sub_add_cancel] using C.field.add_mem h (C.kr i))
    obtain ⟨kx,ky,Q,fq,hq⟩ := ih (fh.prodMk_nhds (fz.snd_nhds.sub fi)) kh kv
    refine ⟨kx,?_,Q,fq,?_⟩
    · change q.2 - (p.2-C.r i) ∈ C.field at ky
      convert C.field.sub_mem ky (C.kr i) using 1
      ring
    · have hlt : C.r i < p.2 := hy.lt_of_ne fun he ↦ hv (he ▸ C.kr i)
      filter_upwards [hq,fi.eventually_lt fz.snd_nhds hlt,fixed_piece C fw fz.fst_nhds hu i]
        with j hj yj xj
      exact .cross (xj.mpr hi) yj.le hj

end PMix.Lineage
end

section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Lineage
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {R₀ : Docket n} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

def ticks (v : Row (n+2)) (l : List (Fin (n+2))) : ℝ := (l.map v).sum

def tally : List (Fin (n+2)) → Fin (n+2) → ℤ
  | [] => fun _ => 0
  | i::l => fun j => (if j = i then 1 else 0) + tally l j

theorem ticks_tally (v : Row (n+2)) (l : List (Fin (n+2))) :
    ticks v l = ∑ i, tally l i • v i := by
  induction l with
  | nil => simp [ticks,tally]
  | cons i l ih =>
    change v i + ticks v l = _
    rw [ih]
    simp [tally, add_smul, Finset.sum_add_distrib, ite_smul]

variable {P : Rows (Fin (n+2))}

theorem Trail.time (a : Trail P w r p l q) : q.2 + ticks r l = p.2 := by
  induction a with
  | hit _ => simp [ticks]
  | @cross p l i q _ _ _ ih =>
    change q.2 + (r i + ticks r l) = p.2
    change q.2 + ticks r l = p.2 - r i at ih
    linarith

end PMix.Lineage
end
