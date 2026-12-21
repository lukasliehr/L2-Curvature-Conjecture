import Curvature.Einstein.Calculus
import Curvature.Wave.Centered.Basic

/-!
# Localizing a smooth symmetric system on a centered cylinder

For `st:einstein-b:local-linear`, use one spatial cutoff for the initial
datum and all the matrix fields. The time coefficient interpolates
between the identity and the original coefficient. All products vanish
on an open neighbourhood of every point outside the larger ball.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.LocalWave
open Wave

variable {d q : ℕ} {R₀ R₁ T lam Λ : ℝ} {Ω : Set (Point d)}

/-- The interpolation has no support or sign requirements on the
arbitrary extensions of the original coefficients off the cylinder. -/
def cut (S : Wave.System d q) (η : Eucl d → ℝ) : Wave.System d q where
  A₀ p := (1 : Operator q) + η p.2 • (S.A₀ p - 1)
  A j p := η p.2 • S.A j p
  B p := η p.2 • S.B p

theorem cut_eq (S : Wave.System d q) {η : Eucl d → ℝ} {p : Point d} (he : η p.2 = 1) :
    (cut S η).A₀ p = S.A₀ p ∧ (∀ j, (cut S η).A j p = S.A j p) ∧ (cut S η).B p = S.B p := by
  simp [cut,he]

theorem cut_zero (S : Wave.System d q) {η : Eucl d → ℝ} {p : Point d} (he : η p.2 = 0) :
    (cut S η).A₀ p = 1 ∧ (∀ j, (cut S η).A j p = 0) ∧ (cut S η).B p = 0 := by
  have hz (A : Operator q) : η p.2 • A = 0 := by
    rw [he]
    exact zero_smul ℝ A
  exact ⟨(congrArg ((1 : Operator q) + ·) (hz _)).trans (add_zero _),fun _ => hz _,hz _⟩

private theorem smooth_product {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : Eucl d → ℝ} (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ ball 0 R₁)
    (ho : IsOpen Ω) (hsub : Icc (-T) T ×ˢ closedBall 0 R₁ ⊆ Ω)
    {A : Point d → E} (hA : ContDiffOn ℝ ∞ A Ω) :
    ContDiffOn ℝ ∞ (fun p => η p.2 • A p) (centeredSlab T) := by
  intro p hp
  by_cases he : p.2 ∈ tsupport η
  · have hm := hsub (show p ∈ Icc (-T) T ×ˢ closedBall 0 R₁ from
      ⟨hp.1,ball_subset_closedBall (hs he)⟩)
    exact ((hη.comp contDiff_snd).contDiffAt.smul
      (hA.contDiffAt (ho.mem_nhds hm))).contDiffWithinAt
  · apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport η).isOpen_compl.mem_nhds he)] with y hy
    exact (congrArg (· • A y) (image_eq_zero_of_notMem_tsupport hy)).trans (zero_smul _ _)

private theorem interpolate {c y w : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (hw : 0 ≤ w)
    (hy : lam * w ≤ y ∧ y ≤ Λ * w) :
    min lam 1 * w ≤ w + c * (y - w) ∧ w + c * (y - w) ≤ max Λ 1 * w := by
  have hl := (mul_le_mul_of_nonneg_right (min_le_left lam 1) hw).trans hy.1
  have hu := hy.2.trans (mul_le_mul_of_nonneg_right (le_max_left Λ 1) hw)
  have hl' : min lam 1 * w ≤ w := mul_le_of_le_one_left hw (min_le_right _ _)
  have hu' : w ≤ max Λ 1 * w := le_mul_of_one_le_left hw (le_max_right _ _)
  have h₀ : 0 ≤ c := hc.1
  have h₁ : 0 ≤ 1 - c := sub_nonneg.mpr hc.2
  constructor
  · linear_combination c * hl + (1 - c) * hl'
  · linear_combination c * hu + (1 - c) * hu'

theorem cut_coercive (S : Wave.System d q) {η : Eucl d → ℝ} {p : Point d}
    (hη : η p.2 ∈ Icc (0:ℝ) 1) (hc : S.CoerciveAt lam Λ p) :
    (cut S η).CoerciveAt (min lam 1) (max Λ 1) p := by
  intro w
  simp only [cut,add_apply,smul_apply,sub_apply,one_apply_eq_self,
    inner_add_right,real_inner_smul_right,inner_sub_right,real_inner_self_eq_norm_sq]
  exact interpolate hη (sq_nonneg _) (hc w)

theorem localize (S : Wave.System d q) (U₀ : Eucl d → Eucl q)
    (hT : 0 < T) (_hr : 0 < R₀) (hR : R₀ < R₁) (hl : 0 < lam) (hle : lam ≤ Λ)
    (ho : IsOpen Ω) (hsub : Icc (-T) T ×ˢ closedBall 0 R₁ ⊆ Ω)
    (hA₀ : ContDiffOn ℝ ∞ S.A₀ Ω) (hA : ∀ j, ContDiffOn ℝ ∞ (S.A j) Ω)
    (hB : ContDiffOn ℝ ∞ S.B Ω) (h₀sym : ∀ p ∈ Ω, IsSelfAdjoint (S.A₀ p))
    (hsym : ∀ j p, p ∈ Ω → IsSelfAdjoint (S.A j p))
    (hco : ∀ p ∈ Ω, S.CoerciveAt lam Λ p) (hu : ContDiff ℝ ∞ U₀) :
    ∃ η : Eucl d → ℝ, ContDiff ℝ ∞ η ∧ (∀ x, η x ∈ Icc 0 1) ∧
      (∀ᶠ x in 𝓝ˢ (closedBall 0 R₀), η x = 1) ∧ tsupport η ⊆ ball 0 R₁ ∧
      Centered (cut S η) T (min lam 1) (max Λ 1) R₁ ∧
      ContDiff ℝ ∞ (fun x => η x • U₀ x) ∧ (∀ x, R₁ ≤ ‖x‖ → η x • U₀ x = 0) ∧
      (∀ x ∈ ball 0 R₀, η x • U₀ x = U₀ x) ∧
      ∀ p ∈ Ioo (-T) T ×ˢ ball 0 R₀,
        (cut S η).A₀ p = S.A₀ p ∧ (∀ j, (cut S η).A j p = S.A j p) ∧ (cut S η).B p = S.B p := by
  obtain ⟨η,hη,hb,he,_,hs,hz⟩ := compact_cutoff (isCompact_closedBall (0 : Eucl d) R₀)
    isOpen_ball (closedBall_subset_ball hR)
  have hzero (x) (hx : R₁ ≤ ‖x‖) : η x = 0 := hz x (by simpa [mem_ball] using hx)
  have hone (x) (hx : x ∈ ball (0:Eucl d) R₀) : η x = 1 :=
    show x ∈ {y | η y = 1} from mem_of_mem_nhds
      (mem_nhdsSet_iff_forall.mp he x (ball_subset_closedBall hx))
  have hm (p : Point d) (hp : p ∈ centeredSlab T) (hx : ‖p.2‖ < R₁) : p ∈ Ω :=
    hsub ⟨hp.1,mem_closedBall_zero_iff.mpr hx.le⟩
  refine ⟨η,hη,hb,he,hs,?_,hη.smul hu,fun x hx => by rw [hzero x hx,zero_smul],
    fun x hx => by rw [hone x hx,one_smul],fun p hp => cut_eq S (hone _ hp.2)⟩
  refine ⟨hT,lt_min hl zero_lt_one,(min_le_left _ _).trans (hle.trans (le_max_left _ _)),
    contDiffOn_const.add (smooth_product hη hs ho hsub (hA₀.sub contDiffOn_const)),
    fun j => smooth_product hη hs ho hsub (hA j),smooth_product hη hs ho hsub hB,
    ⟨1,fun p _ hx => (cut_zero S (p := p) (hzero _ hx)).1⟩,
    fun j => ⟨0,fun p _ hx => (cut_zero S (p := p) (hzero _ hx)).2.1 j⟩,
    ⟨0,fun p _ hx => (cut_zero S (p := p) (hzero _ hx)).2.2⟩,?_,?_,?_⟩
  · intro p hp
    rcases lt_or_ge ‖p.2‖ R₁ with hx|hx
    · change IsSelfAdjoint ((1 : Operator q) + η p.2 • (S.A₀ p - 1))
      have he := h₀sym p (hm p hp hx)
      apply LinearMap.IsSymmetric.isSelfAdjoint
      intro u v
      change ⟪u + η p.2 • (S.A₀ p u - u),v⟫ = ⟪u,v + η p.2 • (S.A₀ p v - v)⟫
      rw [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
        inner_sub_left,inner_sub_right,show ⟪S.A₀ p u,v⟫ = ⟪u,S.A₀ p v⟫ from he.isSymmetric u v]
    · rw [(cut_zero S (p := p) (hzero _ hx)).1]
      exact IsSelfAdjoint.one (Operator q)
  · intro j p hp
    rcases lt_or_ge ‖p.2‖ R₁ with hx|hx
    · exact (IsSelfAdjoint.all _).smul (hsym j p (hm p hp hx))
    · rw [(cut_zero S (p := p) (hzero _ hx)).2.1 j]
      exact IsSelfAdjoint.zero (Operator q)
  · intro p hp
    rcases lt_or_ge ‖p.2‖ R₁ with hx|hx
    · exact cut_coercive S (hb _) (hco p (hm p hp hx))
    · intro w
      rw [(cut_zero S (p := p) (hzero _ hx)).1,one_apply_eq_self,
        real_inner_self_eq_norm_sq]
      exact ⟨mul_le_of_le_one_left (sq_nonneg _) (min_le_right _ _),
        le_mul_of_one_le_left (sq_nonneg _) (le_max_right _ _)⟩

end Curvature.Einstein.LocalWave
