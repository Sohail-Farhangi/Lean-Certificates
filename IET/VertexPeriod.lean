module

public import IET.VertexDual

/-!
# The period map on cycles
Endpoint integration gives an honest linear map into the cochain quotient.
Its kernel can be represented by homogeneous vertex labels.
-/

@[expose] public section

noncomputable section

namespace IET.Vertex

open IET.Endpoint

variable {ι F : Type*} [Field F] {u v : List ι} {q : ι → Fˣ}
    {d d' : Data ι F} {c e c' e' : F}

omit [Field F] in
theorem path_combine {a b a' b' : ι → F}
    (h : Path a b c u e) (h' : Path a' b' c' u e') (f : F → F → F) :
    Path (fun i ↦ f (a i) (a' i)) (fun i ↦ f (b i) (b' i)) (f c c') u (f e e') := by
  induction u generalizing c c' with
  | nil =>
    rw [Path] at h h' ⊢
    exact congrArg₂ f h h'
  | cons i u ih =>
    rw [Path] at h h' ⊢
    exact ⟨congrArg₂ f h.1 h'.1, ih h.2 h'.2⟩

def combine (d d' : Data ι F) (f : F → F → F) : Data ι F :=
  ⟨fun i ↦ f (d.L i) (d'.L i), fun i ↦ f (d.R i) (d'.R i),
   fun i ↦ f (d.l i) (d'.l i), fun i ↦ f (d.r i) (d'.r i)⟩

omit [Field F] in
theorem Paths.combine_data (h : Paths u v d c e) (h' : Paths u v d' c' e') (f : F → F → F) :
    Paths u v (combine d d' f) (f c c') (f e e') :=
  ⟨path_combine h.1 h'.1 f, path_combine h.2 h'.2 f⟩

theorem Paths.translate (h : Paths u v d c e) (t : F) :
    Paths u v (shift d t) (c+t) (e+t) :=
  h.combine_data h (fun x _ ↦ x+t)

theorem fits_shift (hd : Fits q d) (t : F) : Fits q (shift d t) := by
  intro i
  simpa [shift] using hd i

variable [Fintype ι] (hu : OrderList u) (hv : OrderList v)

/-- Choose initial value zero for the computation only. -/
def rep (hu : OrderList u) (hv : OrderList v) (y : Cycles q) : Data ι F :=
  (realize hu hv ((mem_cycles _ _).mp y.property) 0).choose

theorem rep_spec (y : Cycles q) :
    Fits q (rep hu hv y) ∧ Paths u v (rep hu hv y) 0 (0 + ∑ i, y.val i) ∧
      cycle (rep hu hv y) = y.val :=
  (realize hu hv ((mem_cycles _ _).mp y.property) 0).choose_spec

/-- Auxiliary value, independent of the choice of representative. -/
def value (hu : OrderList u) (hv : OrderList v) (y : Cycles q) : Classes q :=
  (line q).mkQ (cochain q (rep hu hv y))

theorem value_eq (y : Cycles q) (hd : Fits q d) (h : Paths u v d c e) (he : cycle d = y.val) :
    value hu hv y = (line q).mkQ (cochain q d) := by
  obtain ⟨hr,hp,hc⟩ := rep_spec hu hv y
  exact class_well_defined hu hv hd hr h hp (hc.trans he.symm)

def period (hu : OrderList u) (hv : OrderList v) (q : ι → Fˣ) :
    Cycles q →ₗ[F] Classes q where
  toFun y := value hu hv y
  map_add' y z := by
    obtain ⟨hy,py,cy⟩ := rep_spec hu hv y
    obtain ⟨hz,pz,cz⟩ := rep_spec hu hv z
    have h := py.combine_data pz (· + ·)
    have hf : Fits q (combine (rep hu hv y) (rep hu hv z) (· + ·)) := by
      intro i
      simp only [combine]
      rw [show ∀ a b c d : F, a+b-(c+d) = a-c+(b-d) by intros; ring, hy, hz]
      ring
    have hc : cycle (combine (rep hu hv y) (rep hu hv z) (· + ·)) = (y+z).val := by
      change _ = y.val + z.val
      rw [← cy, ← cz]
      funext i
      simp only [cycle, combine, Pi.add_apply]
      ring
    rw [value_eq hu hv _ hf h hc, value, value, ← map_add]
    congr 1
    funext i
    simp only [cochain, combine, Pi.add_apply]
    ring
  map_smul' a y := by
    obtain ⟨hy,py,cy⟩ := rep_spec hu hv y
    let f := fun x (_ : F) ↦ a * x
    have h := py.combine_data py f
    have hf : Fits q (combine (rep hu hv y) (rep hu hv y) f) := by
      intro i
      simp only [combine, f]
      rw [← mul_sub, hy]
      ring
    have hc : cycle (combine (rep hu hv y) (rep hu hv y) f) = (a • y).val := by
      change _ = a • y.val
      rw [← cy]
      funext i
      simp only [cycle, combine, Pi.smul_apply, smul_eq_mul, f, mul_sub]
    rw [value_eq hu hv _ hf h hc, value, RingHom.id_apply, ← map_smul]
    congr 1
    funext i
    simp only [cochain, combine, Pi.smul_apply, smul_eq_mul, f]
    ring

theorem period_eq (y : Cycles q) (hd : Fits q d) (h : Paths u v d c e) (he : cycle d = y.val) :
    period hu hv q y = (line q).mkQ (cochain q d) :=
  value_eq hu hv y hd h he

theorem kernel_iff (y : Cycles q) :
    y ∈ (period hu hv q).ker ↔
      ∃ (d : Data ι F) (c e : F), Fits q d ∧ Paths u v d c e ∧ cycle d = y.val ∧
        cochain q d = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hzero
    obtain ⟨hd,hp,hc⟩ := rep_spec hu hv y
    rw [period_eq hu hv y hd hp hc] at hzero
    have hm : cochain q (rep hu hv y) ∈ line q :=
      (Submodule.Quotient.mk_eq_zero _).mp hzero
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hm
    refine ⟨_,_,_, fits_shift hd t, hp.translate t, ?_, ?_⟩
    · rw [← hc]
      funext i
      simp [cycle, shift]
    · funext i
      rw [cochain_shift, ← ht]
      simp [cob, mul_comm]
  · rintro ⟨d,c,e,hd,hp,hc,hz⟩
    rw [period_eq hu hv y hd hp hc, hz, map_zero]

end IET.Vertex

end
