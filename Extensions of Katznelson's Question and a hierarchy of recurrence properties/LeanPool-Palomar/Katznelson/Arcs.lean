module
public import Katznelson.SphereReset

/-! Coordinates on a cyclic covering of a circle, with a cutoff that
vanishes where the fundamental arc meets its neighbor. -/
@[expose] public section
noncomputable section
namespace Katznelson.Sphere

abbrev Deck (s : ℕ) := {a : Torus // s • a = 0}
variable {s : ℕ}

instance deck_compact (s : ℕ) : CompactSpace (Deck s) :=
  isCompact_iff_compactSpace.mp
    (isClosed_eq (continuous_id.nsmul s) continuous_const).isCompact

def part (s : ℕ) (r : Time) : Torus := ((r.val / (s:ℝ) : ℝ) : Torus)

theorem part_cont (s : ℕ) : Continuous (part s) :=
  (AddCircle.continuous_mk' 1).comp (continuous_subtype_val.div_const _)

theorem mult_part (hs : 0 < s) (r : Time) : s • part s r = (r.val:Torus) := by
  rw [part,← AddCircle.coe_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]

def arc (x : Deck s × Time) := x.1.val + part s x.2

theorem arc_cont (s : ℕ) : Continuous (@arc s) :=
  continuous_fst.subtype_val.add ((part_cont _).comp continuous_snd)

theorem mult_arc (hs : 0 < s) (x : Deck s × Time) : s • arc x = (x.2.val:Torus) := by
  rw [arc,smul_add,x.1.property,zero_add,mult_part hs]

theorem arc_surj (hs : 0 < s) : Function.Surjective (@arc s) := by
  intro u
  have h : s • u ∈ (fun r : ℝ => (r:Torus)) '' Set.Icc 0 (0+1) := by
    rw [AddCircle.coe_image_Icc_eq]
    exact Set.mem_univ _
  obtain ⟨r,hr,he⟩ := h
  let t : Time := ⟨r,by simpa using hr⟩
  have ht : s • (u - part s t) = 0 := by
    rw [smul_sub,mult_part hs,sub_eq_zero]
    exact he.symm
  exact ⟨(⟨_,ht⟩,t),sub_add_cancel _ _⟩

theorem arc_unique (hs : 0 < s) (x y : Deck s × Time)
    (h : arc x = arc y) (hne : s • arc x ≠ 0) : x.1.val = y.1.val := by
  have hm (p : Deck s × Time) (hp : s • arc p ≠ 0) : p.2.val ∈ Set.Ico 0 (0+1) := by
    refine ⟨p.2.property.1,?_⟩
    rw [zero_add]
    refine lt_of_le_of_ne p.2.property.2 fun he => hp ?_
    rw [mult_arc hs,he]
    exact AddCircle.coe_period _
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ))
    (hm x hne) (hm y (h ▸ hne))).mp
    ((mult_arc hs x).symm.trans ((congrArg (fun u => s • u) h).trans (mult_arc hs y)))
  unfold arc at h
  rw [show x.2 = y.2 from Subtype.ext he] at h
  exact add_right_cancel h

def active (s : ℕ) (u : Torus) := clip (4 * ‖s • u‖)
theorem active_cont (s : ℕ) : Continuous (active s) :=
  clip_cont.comp (continuous_const.mul (continuous_id.nsmul s).norm)
theorem active_zero {u : Torus} (hu : s • u = 0) : active s u = 0 := by
  simp [active,hu]
theorem active_one {u : Torus} (hu : 1/4 ≤ ‖s • u‖) : active s u = 1 :=
  Set.projIcc_of_right_le zero_le_one (by linarith)

theorem arcs_cover (hs : 0 < s) (u : Torus) :
    active s u = 1 ∨ active s (u + part s (clip (1/2))) = 1 := by
  by_cases h : 1/4 ≤ ‖s • u‖
  · exact Or.inl (active_one h)
  right
  apply active_one
  have he : (clip (1/2)).val = 1/2 :=
    congrArg Subtype.val (clip_val ⟨1/2,by constructor <;> norm_num⟩)
  rw [smul_add,mult_part hs,he]
  have hl := norm_sub_le (s • u + ((1/2 : ℝ):Torus)) (s • u)
  rw [add_sub_cancel_left,AddCircle.norm_half_period_eq,abs_one] at hl
  linarith

end Katznelson.Sphere
end
