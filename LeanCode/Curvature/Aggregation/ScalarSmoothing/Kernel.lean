import Curvature.Aggregation.SpectralSum.CartesianSlope
import Curvature.Sobolev.Cutoff

/-!
# Averages of a field on the slab over small balls

For Lemma `opt:physical`. A kernel is a smooth, even, nonnegative function on `ℝ³` of integral one,
supported in the closed unit ball. The average at length `r` is
`f_r(t,x) = ∫ φ(z) f(t,x-rz) dz`. If `f` is continuous on the closed slab with a continuous spatial
differential and vanishes for `|x| > R`, then so is `f_r` for `0 ≤ r ≤ 1`, it vanishes for
`|x| > R+1`, and its spatial differential is the average of the spatial differential of `f`.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Aggregation.ScalarSmoothing

open Angular (Space)
open SpectralSum (SpaceC1 closedSlab mem_closedSlab spaceD)

/-- The kernels of Lemma `opt:physical`: smooth, even, nonnegative, of integral one and supported in
the closed unit ball. -/
structure Kernel where
  φ : Space → ℝ
  smooth : ContDiff ℝ ∞ φ
  even : ∀ x, φ (-x) = φ x
  nonneg : ∀ x, 0 ≤ φ x
  mass : (∫ x, φ x) = 1
  support : ∀ x, 1 < ‖x‖ → φ x = 0

/-- The average of a mollifier of radius one and its reflection is such a kernel. -/
theorem exists_kernel : Nonempty Kernel := by
  obtain ⟨ρ,hρ,-⟩ := Sobolev.exists_unit_mollifier (V := Space)
  have hi := ρ.integrable
  have hz (x : Space) (hx : 1 < ‖x‖) : ρ.density x = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have h' := ρ.support h
    rw [mem_closedBall_zero_iff,hρ] at h'
    exact hx.not_ge h'
  refine ⟨⟨fun x => (ρ.density x + ρ.density (-x)) / 2,
    (ρ.smooth.add (ρ.smooth.comp contDiff_neg)).div_const _,fun x => ?_,fun x => ?_,?_,
    fun x hx => ?_⟩⟩
  · rw [neg_neg,add_comm]
  · exact div_nonneg (add_nonneg (ρ.nonneg _) (ρ.nonneg _)) zero_le_two
  · rw [integral_div,integral_add hi hi.comp_neg,integral_neg_eq_self,ρ.mass]
    norm_num
  · rw [hz x hx,hz (-x) (by rwa [norm_neg]),add_zero,zero_div]

namespace Kernel

variable (K : Kernel) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S R r : ℝ}

theorem compact : HasCompactSupport K.φ :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Space) 1) fun x hx =>
    K.support x (by simpa using hx)

theorem integrable : Integrable K.φ :=
  K.smooth.continuous.integrable_of_hasCompactSupport K.compact

/-- The average `∫ φ(z) g(x-rz) dz` of a function on `ℝ³`. -/
def slice (r : ℝ) (g : Space → E) (x : Space) : E := ∫ z, K.φ z • g (x - r • z)

/-- The average `f_r(t,x) = ∫ φ(z) f(t,x-rz) dz` of a field on the slab. -/
def average (r : ℝ) (f : ℝ × Space → E) (x : ℝ × Space) : E := ∫ z, K.φ z • f (x.1,x.2 - r • z)

theorem average_slice (f : ℝ × Space → E) (t : ℝ) (x : Space) :
    K.average r f (t,x) = K.slice r (fun y => f (t,y)) x := rfl

/-- The average of a function which vanishes for `|x| > R` vanishes for `|x| > R+1`. -/
theorem slice_support {g : Space → E} (hg : ∀ x, R < ‖x‖ → g x = 0) (hr : r ∈ Icc (0 : ℝ) 1)
    {x : Space} (hx : R + 1 < ‖x‖) : K.slice r g x = 0 := by
  refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · have h : ‖r • z‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg hr.1]
      exact mul_le_one₀ hr.2 (norm_nonneg _) hz
    have h₂ := norm_sub_norm_le x (r • z)
    exact (congrArg _ (hg _ (by linarith))).trans (smul_zero _)
  · exact (congrArg (· • _) (K.support z hz)).trans (zero_smul ℝ _)

theorem average_support {f : ℝ × Space → E} (hf : ∀ x : ℝ × Space, x.1 ∈ Icc 0 S → R < ‖x.2‖ →
    f x = 0) (hr : r ∈ Icc (0 : ℝ) 1) (x : ℝ × Space) (hx : x.1 ∈ Icc 0 S) (h : R + 1 < ‖x.2‖) :
    K.average r f x = 0 :=
  K.slice_support (g := fun y => f (x.1,y)) (fun y hy => hf (x.1,y) hx hy) hr h

/-- The average is continuous on the closed slab. -/
theorem average_continuousOn {f : ℝ × Space → E} (hf : ContinuousOn f (closedSlab S)) :
    ContinuousOn (K.average r f) (closedSlab S) := by
  refine continuousOn_integral_of_compact_support (isCompact_closedBall (0 : Space) 1) ?_
    fun x z _ hz => ?_
  · refine (K.smooth.continuous.comp continuous_snd).continuousOn.smul
      (hf.comp (t := closedSlab S) (f := fun q : (ℝ × Space) × Space => (q.1.1,q.1.2 - r • q.2))
        (by fun_prop) fun q hq => ?_)
    exact mem_closedSlab.mpr (mem_closedSlab.mp hq.1)
  · rw [K.support z (by simpa using hz),zero_smul]

/-- The average of a function of class `C¹` with compact support is differentiable, and the
differential is the average of the differential. -/
theorem slice_hasFDerivAt {g : Space → E} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (x : Space) : HasFDerivAt (K.slice r g) (K.slice r (fderiv ℝ g) x) x := by
  obtain ⟨M,hM⟩ :=
    (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hg.continuous_fderiv one_ne_zero)
  have hφ := K.smooth.continuous
  have hgc := hg.continuous
  have hg' := hg.continuous_fderiv one_ne_zero
  have hF (y : Space) : Continuous fun z => K.φ z • g (y - r • z) := by fun_prop
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ)
    (bound := fun z => K.φ z * M) (F' := fun y z => K.φ z • fderiv ℝ g (y - r • z)) univ_mem
    (Eventually.of_forall fun y => (hF y).aestronglyMeasurable)
    ((hF x).integrable_of_hasCompactSupport K.compact.smul_right)
    (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun z y _ => ?_) (K.integrable.mul_const M)
    (Eventually.of_forall fun z y _ => ?_)
  · rw [norm_smul,Real.norm_of_nonneg (K.nonneg z)]
    exact mul_le_mul_of_nonneg_left (hM _) (K.nonneg z)
  · have h := (hg.differentiable one_ne_zero (y - r • z)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const (r • z))
    exact h.const_smul (K.φ z)

omit [NormedSpace ℝ E] in
/-- A field which vanishes for `|x| > R` has compact support on every slice. -/
theorem slice_compact {f : ℝ × Space → E} (hf : ∀ x : ℝ × Space, x.1 ∈ Icc 0 S → R < ‖x.2‖ →
    f x = 0) {t : ℝ} (ht : t ∈ Icc 0 S) : HasCompactSupport fun y => f (t,y) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Space) R) fun y hy =>
    hf (t,y) ht (by simpa using hy)

/-- The average of a field of class `C¹` in space is of the same class, and its spatial differential
is the average of the spatial differential. -/
theorem average_space {f : ℝ × Space → E} (hf : SpaceC1 S f) (h₀ : ∀ x : ℝ × Space, x.1 ∈ Icc 0 S →
    R < ‖x.2‖ → f x = 0) : SpaceC1 S (K.average r f) ∧ ∀ x : ℝ × Space, x.1 ∈ Icc 0 S →
      spaceD (K.average r f) x = K.average r (spaceD f) x := by
  have hd (x : ℝ × Space) (hx : x.1 ∈ Icc 0 S) : HasFDerivAt (fun y => K.average r f (x.1,y))
      (K.average r (spaceD f) x) x.2 :=
    K.slice_hasFDerivAt (hf.slice hx) (slice_compact h₀ hx) x.2
  have he (x : ℝ × Space) (hx : x.1 ∈ Icc 0 S) : spaceD (K.average r f) x =
      K.average r (spaceD f) x := (hd x hx).fderiv
  exact ⟨⟨K.average_continuousOn hf.continuousOn,fun x hx => (hd x hx).differentiableAt,
    (K.average_continuousOn hf.derivative).congr fun x hx => he x (mem_closedSlab.mp hx)⟩,he⟩

end Kernel

end Curvature.Aggregation.ScalarSmoothing
