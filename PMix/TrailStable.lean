module

public import PMix.TrailStep
public import PMix.TrailDomain
public import PMix.TrailRead

/-! # Stability and endpoint control for each finite itinerary -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

variable {K : Subfield ℝ} {e : K} {B : Board e (n+1)} (C : B.Rows)

variable {J : Type*} {F : Filter J} {W Rr : J → Row (n+2)} {Z : J → Plane} {i : Fin (n+2)}

include C in
theorem Trail.stable (a : Trail B.w B.r p l q)
    (fw : Tendsto W F (𝓝 B.w)) (fr : Tendsto Rr F (𝓝 B.r))
    (fz : Tendsto Z F (𝓝 p)) (hu : p.1 ∉ K) (hv : p.2 ∉ K) :
    q.1 ∉ K ∧ q.2 - p.2 ∈ K ∧
    ∃ Q : J → Plane, Tendsto Q F (𝓝 q) ∧ ∀ᶠ j in F, Trail (W j) (Rr j) (Z j) l (Q j) := by
  induction a generalizing Z with
  | hit h =>
    refine ⟨hu, by rw [sub_self]; exact K.zero_mem, Z,fz,?_⟩
    filter_upwards [fixed_domain C fw fr fz hu hv] with j hj
    exact .hit (hj.mpr h)
  | @cross p l i q hi hy _ ih =>
    have ⟨fh,kh⟩ := fixed_step C fw fz.fst_nhds hu hi
    have fi := tendsto_pi_nhds.mp fr i
    have kv : p.2 - B.r i ∉ K := fun h ↦ hv (by
      simpa only [sub_add_cancel] using K.add_mem h (B.kr i))
    obtain ⟨kx,ky,Q,fq,hq⟩ := ih (fh.prodMk_nhds (fz.snd_nhds.sub fi)) kh kv
    refine ⟨kx,?_,Q,fq,?_⟩
    · change q.2 - (p.2-B.r i) ∈ K at ky
      convert K.sub_mem ky (B.kr i) using 1
      ring
    · have hlt : B.r i < p.2 := hy.lt_of_ne fun he ↦ hv (he ▸ B.kr i)
      filter_upwards [hq,fi.eventually_lt fz.snd_nhds hlt,fixed_piece C fw fz.fst_nhds hu i]
        with j hj yj xj
      exact .cross (xj.mpr hi) yj.le hj

end PMix.Reversal
