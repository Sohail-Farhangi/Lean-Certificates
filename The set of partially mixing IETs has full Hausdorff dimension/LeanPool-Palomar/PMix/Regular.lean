module

public import PMix.Screen
public import PMix.SignGap

/-! # Pathwise arithmetic certificates on the free subfamily -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Tree Matrix Filter Topology
open scoped Matrix
namespace PMix.Window

variable {k : ℕ} {ι : Type*} {A : ι → Square k} {h : Row k} {δ : ℝ}
    {ω : ℕ → ι} {D : Settings A}

def height (A : ι → Square k) (h : Row k) (ω : ℕ → ι) (b : ℕ) :=
  h ᵥ* multiply A (word ω b)

theorem height_add (A : ι → Square k) (h : Row k) (ω : ℕ → ι) (b n : ℕ) :
    height A h ω (b+n) = height A h ω b ᵥ* multiply A (segment ω b n) := by
  rw [height,word_add,multiply_append,← vecMul_vecMul,height]

structure Regular (D : Settings A) (δ : ℝ) (h : Row k) (ω : ℕ → ι) : Prop where
  rich : Rich A δ
  lattice : ∀ i, LatticeAction (A i)
  dir : Direction δ h
  good : Avoids (D.reject h) ω

theorem Qualified.regular_tests [Fintype ι] {P : Dictionary ι} (q : Qualified P A h δ) :
    ∃ D : Settings A, ∃ T : Tests P (fun _ ↦ False), ∀ L : ℕ,
      ∀ ω ∈ (P.marked (fun _ ↦ False) (T.bad L)).survivors, Regular D δ h ω := by
  obtain ⟨D,hd⟩ := q.screen
  obtain ⟨T,hT⟩ := hd.survivor
  exact ⟨D,T,fun L ω hω ↦ ⟨q.rich,q.lattice,q.dir,hT L ω hω⟩⟩

theorem Regular.at_height (r : Regular D δ h ω) (b : ℕ) :
    Direction δ (height A h ω b) := r.dir.image (Admissible.words r.rich.adm _)

def unitHeight (x : Row k) := (total x)⁻¹ • x

theorem Regular.quantitative (r : Regular D δ h ω) :
    ∀ᶠ n : ℕ in atTop, ∀ b ≥ n, ∀ v : Row k, Grid v → v ≠ 0 → ‖v‖ ≤ cutoff D.c n →
      (D.B^n)⁻¹ ≤ |unitHeight (height A h ω b) ⬝ᵥ v| := by
  have hk := r.rich.dim
  have : NeZero k := ⟨by omega⟩
  filter_upwards [r.good] with n hn
  intro b hb v hv hv' hv''
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [add_comm n a,height_add]
  have hs : Signed (multiply A (segment ω a n) *ᵥ v) :=
    Classical.byContradiction fun hsg ↦ hn a (.inr (.inr ⟨v,hv,hv',hv'',hsg⟩))
  have hg := sign_gap (LatticeAction.words r.lattice _) hv hs (r.at_height a).nonneg
  have he := Stretch.words r.rich.adm D.stretch (segment ω a n)
  rw [seg_len] at he
  have ht := he.grows _ (r.at_height a).nonneg
  have hu := ((r.at_height a).image (Admissible.words r.rich.adm (segment ω a n))).pos
  rw [unitHeight,smul_dotProduct,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hu,
    le_inv_mul_iff₀ hu,← div_eq_mul_inv,div_le_iff₀ he.pos,mul_comm _ (D.B ^ n)]
  exact ht.trans (mul_le_mul_of_nonneg_left hg he.pos.le)


def Independent (x : Row k) := ∀ v, Grid v → v ≠ 0 → x ⬝ᵥ v ≠ 0

theorem Regular.limit_independent (r : Regular D δ h ω) {x : Row k}
    (hx : MapClusterPt x atTop (fun b ↦ unitHeight (height A h ω b))) :
    Independent x := by
  intro v hv hv'
  obtain ⟨p,hp,hpx⟩ := hx.tendsto_subseq
  obtain ⟨n,hn,hv''⟩ := (r.quantitative.and
    ((cutoff_top D.rate).eventually (eventually_ge_atTop ‖v‖))).exists
  have hc : Continuous (fun y : Row k ↦ |y ⬝ᵥ v|) := by unfold dotProduct; fun_prop
  have hl : (D.B^n)⁻¹ ≤ |x ⬝ᵥ v| := by
    refine ge_of_tendsto (hc.continuousAt.tendsto.comp hpx) ?_
    filter_upwards [hp.tendsto_atTop.eventually (eventually_ge_atTop n)] with j hj
    exact hn _ hj v hv hv' hv''
  have hb := D.two
  exact abs_pos.mp ((by positivity : 0 < (D.B^n)⁻¹).trans_le hl)

end PMix.Window
