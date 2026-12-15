module

public import NilBohr.ComponentsLocalChart
public import NilBohr.ComponentsTriangular

/-!
# Lifting local roots through a central extension

In the product chart of a central extension the square of (q,v) has
coordinates (q²,d(q)+2v). It is enough that d be continuous near the
identity. No differentiability of the extension is assumed.
-/

@[expose] public section
noncomputable section

namespace NilBohr.HKM.LocalExtension

open Function Filter Set NilSystems.Components
open scoped Topology

variable {G Q A ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    {π : G →* Q}

namespace Coordinates

variable (c : Coordinates π ι)

omit [IsTopologicalGroup G] [IsTopologicalGroup Q] in
theorem target : ((1 : Q),(0 : ι → ℝ)) ∈ c.e.target := by
  rw [← c.zero]
  exact c.e.map_source c.src

omit [IsTopologicalGroup G] [IsTopologicalGroup Q] in
theorem inv_zero : c.e.symm (1,0) = 1 := by rw [← c.zero,c.e.left_inv c.src]

omit [IsTopologicalGroup G] [IsTopologicalGroup Q] in
theorem s_eq (q : Q) : c.s q = c.e.symm (q,0) := by rw [c.eqn,c.jzero,mul_one]

omit [IsTopologicalGroup G] [IsTopologicalGroup Q] in
theorem s_zero : c.s 1 = 1 := (c.s_eq _).trans c.inv_zero

def d (q : Q) := (c.e (c.s q * c.s q)).2

omit [IsTopologicalGroup G] [IsTopologicalGroup Q] in
theorem d_zero : c.d 1 = 0 := by rw [d,c.s_zero,mul_one,c.zero]

omit [IsTopologicalGroup G] [IsTopologicalGroup Q] in
theorem s_cont : ∀ᶠ q in 𝓝 (1 : Q), ContinuousAt c.s q := by
  have ht : Continuous (fun q : Q => (q,(0 : ι → ℝ))) := continuous_id.prodMk continuous_const
  filter_upwards [ht.continuousAt.preimage_mem_nhds (c.e.open_target.mem_nhds c.target)] with q hq
  rw [show c.s = fun q => c.e.symm (q,0) from funext c.s_eq]
  exact (c.e.continuousAt_symm (x := (q,0)) hq).comp (f := fun q : Q => (q,0)) ht.continuousAt

omit [IsTopologicalGroup Q] [IsTopologicalGroup G] in
theorem s_tendsto : Tendsto c.s (𝓝 1) (𝓝 1) := by
  simpa only [c.s_zero] using (c.s_cont.self_of_nhds).tendsto

omit [IsTopologicalGroup Q] in
theorem s_sq_src : ∀ᶠ q in 𝓝 (1 : Q), c.s q * c.s q ∈ c.e.source := by
  have hs := c.s_tendsto.mul c.s_tendsto
  rw [one_mul] at hs
  exact hs (c.e.open_source.mem_nhds c.src)

omit [IsTopologicalGroup Q] in
theorem d_cont : ∀ᶠ q in 𝓝 (1 : Q), ContinuousAt c.d q := by
  filter_upwards [c.s_cont,c.s_sq_src] with q hq h
  exact ((c.e.continuousAt h).comp (f := fun q => c.s q * c.s q) (hq.mul hq)).snd

omit [IsTopologicalGroup Q] in
theorem d_tendsto : Tendsto c.d (𝓝 1) (𝓝 0) := by
  simpa only [c.d_zero] using (c.d_cont.self_of_nhds).tendsto

omit [IsTopologicalGroup Q] in
theorem s_sq : ∀ᶠ q in 𝓝 (1 : Q), c.s q * c.s q = c.s (q*q) * c.j (c.d q) := by
  have ht : Continuous (fun q : Q => (q,(0 : ι → ℝ))) := continuous_id.prodMk continuous_const
  filter_upwards [c.s_sq_src,ht.continuousAt.preimage_mem_nhds
    (c.e.open_target.mem_nhds c.target)] with q hq ht'
  have hp : π (c.s q) = q := by
    rw [← c.proj,c.s_eq,c.e.right_inv ht']
  have he : c.e (c.s q * c.s q) = (q*q,c.d q) :=
    Prod.ext (by rw [c.proj,map_mul,hp]) rfl
  exact (c.e.left_inv hq).symm.trans ((congrArg c.e.symm he).trans (c.eqn _ _))

def sq (z : Q × (ι → ℝ)) := (z.1*z.1,c.d z.1 + (z.2 + z.2))

theorem squaring :
    ∀ᶠ z in 𝓝 ((1 : Q),(0 : ι → ℝ)), c.sq z ∈ c.e.target ∧
      c.e.symm z * c.e.symm z = c.e.symm (c.sq z) := by
  have hq : ContinuousAt (Prod.fst : Q × (ι → ℝ) → Q) (1,0) := continuousAt_fst
  have hv : ContinuousAt (Prod.snd : Q × (ι → ℝ) → (ι → ℝ)) (1,0) := continuousAt_snd
  have hd : ContinuousAt (c.d ∘ Prod.fst) ((1 : Q),(0 : ι → ℝ)) := by
    apply ContinuousAt.comp _ hq
    exact c.d_cont.self_of_nhds
  have hc : ContinuousAt c.sq (1,0) := (hq.mul hq).prodMk_nhds (hd.add (hv.add hv))
  have ht : Tendsto c.sq (𝓝 (1,0)) (𝓝 (1,0)) := by
    simpa only [sq,c.d_zero,zero_add,mul_one] using hc.tendsto
  filter_upwards [ht (c.e.open_target.mem_nhds c.target),
    (continuous_fst.tendsto ((1 : Q),(0 : ι → ℝ))).eventually c.s_sq] with z hz he
  refine ⟨hz,?_⟩
  rcases z with ⟨q,v⟩
  change c.s q * c.s q = c.s (q*q) * c.j (c.d q) at he
  change c.e.symm (q,v) * c.e.symm (q,v) = c.e.symm (q*q,c.d q+(v+v))
  rw [c.eqn,c.eqn,c.add,c.add,← mul_assoc (c.s (q*q)),← he]
  rw [mul_assoc _ (c.j v),← mul_assoc (c.j v),c.cent]
  simp only [mul_assoc]

omit [IsTopologicalGroup G] [IsTopologicalGroup Q] in
theorem sq_inj (R : LocalRoots Q) (x y : Q × (ι → ℝ)) (hx : x.1 ∈ R.U)
    (hy : y.1 ∈ R.U) (he : c.sq x = c.sq y) : x = y := by
  have h := R.inj hx hy (congrArg Prod.fst he)
  apply Prod.ext h
  have hv : c.d x.1 + (x.2+x.2) = c.d y.1 + (y.2+y.2) := congrArg Prod.snd he
  rw [h,add_right_inj] at hv
  funext i
  have hi := congrFun hv i
  simp only [Pi.add_apply] at hi
  linarith

variable [Fintype ι]

omit [IsTopologicalGroup G] [IsTopologicalGroup Q] in
theorem sq_step (R : LocalRoots Q) (z : Q × (ι → ℝ)) (hz : z.1 ∈ R.U) :
    c.sq (R.step (c.d ∘ R.s) z) = z := by
  apply Prod.ext (R.sq z.1 hz)
  funext i
  simp only [sq,LocalRoots.step,comp_apply,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

omit [IsTopologicalGroup Q] in
theorem step_cont (R : LocalRoots Q) :
    ∀ᶠ z in 𝓝 ((1 : Q),(0 : ι → ℝ)), ContinuousAt (R.step (c.d ∘ R.s)) z := by
  have hs : Tendsto R.s (𝓝 1) (𝓝 1) := by
    simpa only [R.one] using (R.cont.continuousAt (R.ho.mem_nhds R.h1)).tendsto
  have ht := continuous_fst.tendsto ((1 : Q),(0 : ι → ℝ))
  filter_upwards [ht (R.ho.mem_nhds R.h1),ht.eventually (hs.eventually c.d_cont)] with z hz hd
  have hq := (R.cont.continuousAt (R.ho.mem_nhds hz)).comp (f := @Prod.fst Q (ι → ℝ))
    (continuousAt_fst (p := z))
  have hu : ContinuousAt (fun w : Q × (ι → ℝ) => c.d (R.s w.1)) z := by
    exact hd.comp (f := R.s ∘ Prod.fst) hq
  have hv : ContinuousAt Prod.snd z := continuousAt_snd
  exact hq.prodMk_nhds ((continuousAt_const (y := (2 : ℝ)⁻¹)).smul (hv.sub hu))

include c in
theorem roots [T2Space Q] [LocallyCompactSpace Q] (R : LocalRoots Q) : Nonempty (LocalRoots G) := by
  let t := R.step (c.d ∘ R.s)
  let V := {z : Q × (ι → ℝ) | z ∈ c.e.target ∧ z.1 ∈ R.U ∧ ContinuousAt t z ∧
    c.sq z ∈ c.e.target ∧ c.e.symm z * c.e.symm z = c.e.symm (c.sq z)}
  have hv : V ∈ 𝓝 (1,0) := inter_mem (c.e.open_target.mem_nhds c.target)
    (inter_mem ((continuous_fst.tendsto _ ) (R.ho.mem_nhds R.h1))
      (inter_mem (c.step_cont R) c.squaring))
  have hs : Tendsto R.s (𝓝 1) (𝓝 1) := by
    simpa only [R.one] using (R.cont.continuousAt (R.ho.mem_nhds R.h1)).tendsto
  obtain ⟨W,ho,h1,hw,hm,ht⟩ := R.step_trap (c.d ∘ R.s) (c.d_tendsto.comp hs) V hv
  let U := c.e.source ∩ c.e ⁻¹' W
  let s (x : G) := c.e.symm (t (c.e x))
  have htarget (x : G) (hx : x ∈ U) : t (c.e x) ∈ c.e.target := (hw (hm hx.2)).1
  have hcoord (x : G) (hx : x ∈ U) : c.e (s x) = t (c.e x) := c.e.right_inv (htarget x hx)
  have hmaps : MapsTo s U U := by
    intro x hx
    exact ⟨c.e.map_target (htarget x hx),show c.e (s x) ∈ W by rw [hcoord x hx]; exact hm hx.2⟩
  have hsq (x : G) (hx : x ∈ U) : x*x = c.e.symm (c.sq (c.e x)) := by
    have he := (hw hx.2).2.2.2.2
    rwa [c.e.left_inv hx.1] at he
  refine ⟨{
    U := U
    s := s
    ho := c.e.isOpen_inter_preimage ho
    h1 := ⟨c.src,show c.e 1 ∈ W by rwa [c.zero]⟩
    cont := ?_
    maps := hmaps
    sq := ?_
    inj := ?_
    shrink := ?_
  }⟩
  · intro x hx
    have he : ContinuousAt t (c.e x) := (hw hx.2).2.2.1
    exact ((c.e.continuousAt_symm (htarget x hx)).comp
      (f := t ∘ c.e) (he.comp (c.e.continuousAt hx.1))).continuousWithinAt
  · intro x hx
    rw [hsq _ (hmaps hx),hcoord x hx]
    exact (congrArg c.e.symm (c.sq_step R _ (hw hx.2).2.1)).trans (c.e.left_inv hx.1)
  · intro x hx y hy he
    apply c.e.injOn hx.1 hy.1
    apply c.sq_inj R _ _ (hw hx.2).2.1 (hw hy.2).2.1
    apply c.e.symm.injOn (hw hx.2).2.2.2.1 (hw hy.2).2.2.2.1
    exact (hsq x hx).symm.trans (he.trans (hsq y hy))
  · intro B hb
    have hb' : c.e.symm ⁻¹' B ∈ 𝓝 (1,0) := by
      rw [← c.zero]
      exact c.e.tendsto_symm c.src hb
    have he (x : G) (hx : x ∈ U) (n : ℕ) : c.e (s^[n] x) = t^[n] (c.e x) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply',iterate_succ_apply' t,hcoord _ (hmaps.iterate n hx),ih]
    filter_upwards [ht _ hb'] with n hn
    intro x hx
    have hi : c.e.symm (t^[n] (c.e x)) ∈ B := hn hx.2
    rwa [← he x hx,c.e.left_inv (hmaps.iterate n hx).1] at hi

end Coordinates

theorem local_roots [Fintype ι] [T2Space G] [T2Space Q] [LocallyCompactSpace Q]
    [AddCommGroup A] [TopologicalSpace A] [CompactSpace A]
    {L : LocalChart A ι} {k : Multiplicative A →* G}
    (h : LocalExtension L π k) (R : LocalRoots Q) : Nonempty (LocalRoots G) := by
  obtain ⟨c⟩ := h.coordinates
  exact c.roots R

end NilBohr.HKM.LocalExtension
