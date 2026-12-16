module
public import Katznelson.SmallTests

/-! Exact minima in the finite rotation questions. The upper bound four is
localized to one explicitly named input, a four-colorable Bohr set. -/
@[expose] public section
namespace Katznelson
open Set
variable {R S : Set ℕ} {d q : ℕ} {ε : ℝ}

theorem Colorable.subset (h : Colorable R q) (hs : S ⊆ R) : Colorable S q := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun n hn => hc n (hs hn)⟩

theorem open_hits (d : ℕ) (ε : ℝ) (n : ℕ) :
    IsOpen {α : Fin d → Torus | Hits α ε n} := by
  let U (j : Fin d) := {α : Fin d → Torus | ‖n • α j‖ < ε}
  have ho (j : Fin d) : IsOpen (U j) :=
    isOpen_lt ((continuous_nsmul n).comp (continuous_apply j)).norm continuous_const
  have he : {α : Fin d → Torus | Hits α ε n} = ⋂ j, U j := by
    ext
    simp only [Hits, U, mem_iInter, mem_ofPred_eq]
  exact he ▸ isOpen_iInter_of_finite ho

theorem Tests.finite (h : Tests R d ε) :
    ∃ S ⊆ R, S.Finite ∧ 0 ∉ S ∧ Tests S d ε := by
  let I := {r : ℕ // r ∈ R ∧ 0 < r}
  let U (r : I) := {α : Fin d → Torus | Hits α ε r.val}
  have hu : univ ⊆ ⋃ r : I, U r := by
    intro α _
    obtain ⟨r,hr,hp,ha⟩ := h α
    exact mem_iUnion.mpr ⟨⟨r,hr,hp⟩,ha⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U (fun _ => open_hits _ _ _) hu
  refine ⟨Subtype.val '' (↑F : Set I),?_,F.finite_toSet.image _,?_,?_⟩
  · rintro _ ⟨r,_,rfl⟩
    exact r.property.1
  · rintro ⟨r,_,hr⟩
    exact r.property.2.ne' hr
  · intro α
    obtain ⟨r,hr,ha⟩ := mem_iUnion₂.mp (hF (mem_univ α))
    exact ⟨r,⟨r,hr,rfl⟩,r.property.2,ha⟩

def LeastColors (P : Set ℕ → Prop) (q : ℕ) : Prop :=
  (∃ R, 0 ∉ R ∧ P R ∧ Colorable R q) ∧
  ∀ k < q, ∀ R : Set ℕ, P R → ¬ Colorable R k

def FiniteTest (d : ℕ) (R : Set ℕ) := R.Finite ∧ Tests R d (1/(d:ℝ))

theorem lower_finite (hd : 0 < d) (k : ℕ) (hk : k < min (d+1) 4)
    (S : Set ℕ) (h : FiniteTest d S) : ¬ Colorable S k := by
  rcases Nat.eq_zero_or_pos k with he | hp
  · subst k
    rintro ⟨c,_⟩
    exact Fin.elim0 (c 0)
  have h₁ : 0 < (k : ℝ) := by positivity
  have h₂ : (k : ℝ) ≤ d := by exact_mod_cast (show k ≤ d by omega)
  exact tests_not_colorable h.2 hd hp (by omega) (one_div_le_one_div_of_le h₁ h₂)

theorem least_one : LeastColors (FiniteTest 1) 2 := by
  refine ⟨⟨{1},by simp,⟨finite_singleton _,?_⟩,example_one⟩,lower_finite (d := 1) (by decide)⟩
  simpa using tests_one

theorem least_two : LeastColors (FiniteTest 2) 3 := by
  refine ⟨⟨{1,2,4},by simp,⟨by simp,?_⟩,example_two⟩,lower_finite (d := 2) (by decide)⟩
  simpa using tests_two

theorem chromatic_minima (h : Bohr R) (hc : Colorable R 4) (h0 : 0 ∉ R)
    (hd : 0 < d) :
    LeastColors (fun S => BohrRank S d) 4 ∧ LeastColors (FiniteTest d) (min (d+1) 4) := by
  refine ⟨⟨⟨R,h0,h d hd,hc⟩,?_⟩,?_⟩
  · intro k hk S hs hco
    exact tests_not_colorable (hs (1/3) (by norm_num)) hd
      (show 0 < 3 by decide) le_rfl (by norm_num) (hco.mono (by omega))
  · rcases (show d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with rfl | rfl | hl
    · exact least_one
    · exact least_two
    obtain ⟨S,hs,hf,hz,ht⟩ := (h d hd (1/d) (by positivity)).finite
    exact ⟨⟨S,hz,⟨hf,ht⟩,(hc.subset hs).mono (by omega)⟩,lower_finite hd⟩

end Katznelson
