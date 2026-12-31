module

public import PCoeff.LineageRel
public import PCoeff.LineageCarry
public import PCoeff.FabricSong
public import PMix.CountMatch
public import PMix.CountChart

/-! # Convergence of canonical counts in the moving charts -/
@[expose] public section
noncomputable section

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


def steady (u : U.states ω) (t : ℝ) (p : Plane) :=
  Twist.first u.val.1.2 (p.2+t-(A.flow u t p).2)

set_option maxHeartbeats 420000 in
theorem tallyNow_limit {z : ℕ → Plane} {k : ℕ → ℕ} (ht : 0 ≤ t)
    (hk : Tendsto (fun j ↦ (U.scaleAt ω (b j))⁻¹*(k j:ℝ)) atTop (𝓝 t))
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) (hz : Tendsto z atTop (𝓝 p))
    (hp : p ∈ domain U.ch.row u.val.1.1 u.val.1.2)
    (hu : p.1 ∉ (A.Frame u).field) (hv : p.2+t ∉ (A.Frame u).field)
    (hz' : ∀ᶠ j in atTop, 0 ≤ (z j).2) :
    ∀ᶠ j in atTop, tallyNow U ω (b j) (k j) (z j) = A.steady u t p := by
  obtain ⟨i,hi,hy⟩ := hp
  have h := U.docket.sound
  have hx : p.1 ∈ base u.val.1.1 :=
    piece_subset_base h.1 (fun j ↦ (h.2.2 j).1) (A.Frame u).pos i hi
  obtain ⟨l,q,hq⟩ := trail_exists (p := (p.1,p.2+t)) (r:=(A.Frame u).r) (A.Frame u).valid (A.Frame u).pos (by rw [A.roof]; exact A.min_roof u)
    A.reg.rich.pos hx (add_nonneg hy.1 ht)
  have hw : Tendsto (U.wAt ω ∘ b) atTop (𝓝 (A.Frame u).w) := hb.fst_nhds.fst_nhds
  have hr : Tendsto (U.rAt ω ∘ b) atTop (𝓝 (A.Frame u).r) := by rw [A.roof]; exact hb.fst_nhds.snd_nhds
  have hs := hz.fst_nhds.prodMk_nhds (hz.snd_nhds.add hk)
  obtain ⟨_,_,Q,_,h⟩ := Trail.stable (A.Frame u) hq hw hr hs hu hv
  have he : A.flow u t p = q := by
    unfold flow
    rw [(A.Frame u).up]
    rw [Trail.read (A.Frame u) hq]
  have htally : coord u.val.1.2 (tally l) = p.2+t-q.2 := by
    rw [eq_sub_iff_add_eq,add_comm]
    have ha := hq.time
    rw [ticks_tally,A.roof] at ha
    exact ha
  rw [A.roof] at hr
  rw [steady,he,← htally]
  filter_upwards [h,hz',first_rel hr (fun j ↦ A.rel u (b j)) (tally l)] with j hj hyj hst
  unfold tallyNow
  rw [← A.ticks_now (p := z j) (j := b j) (k := k j) hyj hj]
  exact hst

end Admitted
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


def crossNow (U : Atlas n) (ω : ℕ → Fin U.m) (t : ℝ) (j : ℕ) :=
  tallyNow U ω j (delay U ω t j)

def crossThen (u : U.states ω) (t : ℝ) (p : Plane) :=
  (A.Frame u).tallyAt t ((A.Frame u).put p.1 p.2)

theorem steady_cross (hp : p ∈ domain U.ch.row u.val.1.1 u.val.1.2) :
    A.steady u t p = A.crossThen u t p := by
  obtain ⟨i,hi,hy⟩ := hp
  have he : (A.Frame u).ht ((A.Frame u).put p.1 p.2) = p.2 :=
    congrArg Prod.snd ((A.Frame u).recover hi (by rw [A.roof]; exact hy))
  unfold crossThen Sheet.tallyAt
  rw [he,A.roof]
  rfl

theorem cross_approach (ht : 0 ≤ t) (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) :
    ∀ᵐ p ∂volume.restrict (domain U.ch.row u.val.1.1 u.val.1.2),
      Weak.Approaches (crossNow U ω t ∘ b) (A.crossThen u t) p := by
  filter_upwards [ae_restrict_mem (domain_meas U.ch.row _ _),
    ae_restrict_of_ae (generic_plane (A.Frame u).field t),
    ae_restrict_of_ae (generic_plane (A.Frame u).field 0)] with p hp hh hz
  have hy : 0 ≤ p.2 := by obtain ⟨_,_,h⟩ := hp; exact h.1
  have h0 : 0 < p.2 := hy.lt_of_ne fun he ↦ hz.2 (by rw [← he,add_zero]; exact
    (A.Frame u).field.zero_mem)
  apply Weak.by_seq
  intro a ha z h
  rw [← A.steady_cross hp]
  refine tendsto_const_nhds.congr' (EventuallyEq.symm ?_)
  exact A.tallyNow_limit (b := b ∘ a) (k := delay U ω t ∘ b ∘ a) ht
    ((A.delay_limit ht).comp (hbig.comp ha)) (hb.comp ha) h hp hh.1 hh.2
    (h.snd_nhds.eventually (Ici_mem_nhds h0))

end Admitted
end PMix.Lineage.Atlas
end
