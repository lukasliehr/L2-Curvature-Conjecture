import Curvature.Optical.Alignment.FaceFrame
import Curvature.Optical.FixedFace.Traces.Planar
import Curvature.Optical.Hodge.Analysis.Time
import Curvature.Sharp.Euclidean.Energy

/-!
# The Euclidean energy of smooth lists on a slab

For Lemma `st:fd115-3:normal-coefficients`. A list which is smooth up to both caps has the classical
derivatives as weak derivatives, and its time representative is the classical slice. The trace at
time zero is bounded in `H^{1/2}` by the norm of `H¹`. For a slab of length at most one, bounds on
every slice give the bounds in `L²(dt dy)` and in `L^∞_yL²_t`.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Sharp (RealEnergy openSlab slab time)
open Sharp.Euclidean (energy realSize)
open Sobolev (Gradient HasWeakDeriv L2Class axis classicalGradient)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : ℝ}

set_option quotPrecheck false in
local notation "𝓧" => Icc (0:ℝ) S ×ˢ (univ : Set R₂)

/-! ### One slice -/

section Slice
variable [FiniteDimensional ℝ E]

theorem half_le_one (u : L2Class 2 E) : realSize (1/2) u ≤ realSize 1 u := by
  refine eLpNorm_mono fun ξ => ?_
  rw [norm_smul,norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hw := Sobolev.one_le_weight ξ
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hw (by norm_num)

/-- The inclusion of `H¹` in `H^{1/2}` for classical derivatives. -/
theorem half_classical {f : R₂ → E} (hf : ContDiff ℝ 1 f) (h₂ : MemLp f 2 volume)
    (hd : MemLp (classicalGradient f) 2 volume) : realSize (1/2) (h₂.toLp f) ≤
      eLpNorm f 2 volume + eLpNorm (classicalGradient f) 2 volume := by
  obtain ⟨u,hu,hn⟩ := FixedFace.Traces.classical_space hf h₂ hd
  refine (half_le_one _).trans ?_
  have h := Sharp.Euclidean.realSize_physical zero_le_one u
  rw [hu] at h
  have hb : ‖u‖ ≤ ‖h₂.toLp f‖ + ‖hd.toLp _‖ := le_of_sq_le_sq
    (by nlinarith [mul_nonneg (norm_nonneg (h₂.toLp f)) (norm_nonneg (hd.toLp _))])
    (add_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [h,← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal hb).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),ofReal_norm,ofReal_norm,Lp.enorm_toLp,
    Lp.enorm_toLp]

end Slice

theorem gradient_smul_le {f : R₂ → ℝ} {w : R₂ → E} {y : R₂} (hf : DifferentiableAt ℝ f y)
    (hw : DifferentiableAt ℝ w y) : ‖classicalGradient (fun y => f y • w y) y‖ ≤
      |f y| * ‖classicalGradient w y‖ + ‖w y‖ * ‖classicalGradient f y‖ := by
  let r : Gradient 2 E := WithLp.toLp 2 fun i => fderiv ℝ f y (axis i) • w y
  have h : classicalGradient (fun y => f y • w y) y = f y • classicalGradient w y + r :=
    PiLp.ext fun i => by
      change fderiv ℝ (fun y => f y • w y) y (axis i) = _
      rw [fderiv_fun_smul hf hw]
      rfl
  have hn : ‖r‖ = ‖w y‖ * ‖classicalGradient f y‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity),mul_pow,Sobolev.gradient_norm_sq,
      Sobolev.gradient_norm_sq,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖fderiv ℝ f y (axis i) • w y‖ ^ 2 = ‖w y‖ ^ 2 * ‖fderiv ℝ f y (axis i)‖ ^ 2
    rw [norm_smul]
    ring
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [hn,norm_smul,Real.norm_eq_abs]

/-! ### The slab -/

omit [InnerProductSpace ℝ E] in
theorem slab_top_le {f : ℝ × R₂ → E} {M : ℝ≥0∞} (h : ∀ t ∈ Icc 0 S, ∀ y, ‖f (t,y)‖ₑ ≤ M) :
    eLpNorm f ⊤ (slab S) ≤ M := by
  rw [eLpNorm_exponent_top,Sharp.slab_closed]
  refine eLpNormEssSup_le_of_ae_enorm_bound ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z hz
  exact h z.1 hz.1 z.2

omit [InnerProductSpace ℝ E] in
theorem slab_two_le {f : ℝ × R₂ → E} (hf : AEStronglyMeasurable f (slab S)) (hS : S ≤ 1)
    {M : ℝ≥0∞} (h : ∀ t ∈ Icc 0 S, eLpNorm (fun y => f (t,y)) 2 volume ≤ M) :
    eLpNorm f 2 (slab S) ≤ M := by
  rw [← Sharp.tx_two hf]
  have hb : ∀ᵐ t ∂time S, ‖eLpNorm (fun y => f (t,y)) 2 volume‖ₑ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using h t ht
  refine (eLpNorm_le_of_ae_enorm_bound hb).trans ?_
  rw [time,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,smul_eq_mul]
  exact mul_le_of_le_one_right' (ENNReal.rpow_le_one (ENNReal.ofReal_le_one.mpr hS)
    (by positivity))

omit [InnerProductSpace ℝ E] in
theorem ray_two_le {f : ℝ × R₂ → E} (hS : S ≤ 1) {M : ℝ≥0∞}
    (h : ∀ t ∈ Icc 0 S, ∀ y, ‖f (t,y)‖ₑ ≤ M) : Sharp.Q S f ≤ M := by
  unfold Sharp.Q Sharp.xt
  rw [eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_enorm_bound (.of_forall fun y => ?_)
  have hb : ∀ᵐ t ∂time S, ‖f (t,y)‖ₑ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using h t ht y
  rw [enorm_eq_self]
  refine (eLpNorm_le_of_ae_enorm_bound hb).trans ?_
  rw [time,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,smul_eq_mul]
  exact mul_le_of_le_one_right' (ENNReal.rpow_le_one (ENNReal.ofReal_le_one.mpr hS)
    (by positivity))

/-- The time derivative on the slab, from one side at the caps. -/
def slabRate (S : ℝ) (v : ℝ × R₂ → E) (z : ℝ × R₂) : E :=
  fderivWithin ℝ v (Icc 0 S ×ˢ univ) z (1,0)

/-- The gradient `∂_y` of the slices. -/
def slabGradient (v : ℝ × R₂ → E) (z : ℝ × R₂) : Gradient 2 E :=
  classicalGradient (fun y => v (z.1,y)) z.2

variable {v : ℝ × R₂ → E}

theorem slabGradient_eq (hv : ContDiffOn ℝ ∞ v 𝓧) {z : ℝ × R₂} (hz : z ∈ 𝓧) :
    slabGradient v z = WithLp.toLp 2 fun i => fderivWithin ℝ v 𝓧 z (0,axis i) :=
  PiLp.ext fun i => (MassiveShear.Face.fderiv_section (S := S) hz.1
    ((hv z hz).differentiableWithinAt (by simp)) (axis i)).2.symm

theorem slab_unique (hS : 0 < S) : UniqueDiffOn ℝ 𝓧 :=
  (uniqueDiffOn_Icc hS).prod uniqueDiffOn_univ

theorem slabRate_continuous (hS : 0 < S) (hv : ContDiffOn ℝ ∞ v 𝓧) :
    ContinuousOn (slabRate S v) 𝓧 :=
  (hv.continuousOn_fderivWithin (slab_unique hS) (by simp)).clm_apply continuousOn_const

theorem slabGradient_continuous (hS : 0 < S) (hv : ContDiffOn ℝ ∞ v 𝓧) :
    ContinuousOn (slabGradient v) 𝓧 :=
  ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => E)).comp_continuousOn (continuousOn_pi.mpr fun _ =>
    (hv.continuousOn_fderivWithin (slab_unique hS) (by simp)).clm_apply
      continuousOn_const)).congr fun _ hz => slabGradient_eq hv hz

theorem strip_measurable {F : Type*} [NormedAddCommGroup F] [SecondCountableTopology F]
    {f : ℝ × R₂ → F} (hf : ContinuousOn f 𝓧) : AEStronglyMeasurable f (slab S) := by
  rw [Sharp.slab_closed]
  exact hf.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)

theorem slice_smooth (hv : ContDiffOn ℝ ∞ v 𝓧) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ContDiff ℝ ∞ fun y => v (t,y) :=
  contDiffOn_univ.mp (hv.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht,hx⟩)

variable [FiniteDimensional ℝ E]

/-- The Euclidean energy of a list which is smooth up to the caps, for bounds of all its slices and
of the time derivative. -/
theorem energy_smooth_le (hS : 0 < S) (hS₁ : S ≤ 1) (hv : ContDiffOn ℝ ∞ v 𝓧) {M₀ M₁ M₂ : ℝ≥0∞}
    (h₀ : ∀ t ∈ Icc 0 S, eLpNorm (fun y => v (t,y)) 2 volume ≤ M₀)
    (h₁ : ∀ t ∈ Icc 0 S, eLpNorm (classicalGradient fun y => v (t,y)) 2 volume ≤ M₁)
    (h₂ : eLpNorm (slabRate S v) 2 (slab S) ≤ M₂) (hM₀ : M₀ < ⊤) (hM₁ : M₁ < ⊤) (hM₂ : M₂ < ⊤) :
    energy S v ≤ M₂ + M₁ + M₀ + (M₀ + M₁) := by
  have hm : AEStronglyMeasurable v (slab S) := strip_measurable hv.continuousOn
  have hg : AEStronglyMeasurable (slabGradient v) (slab S) :=
    strip_measurable (slabGradient_continuous hS hv)
  have ho : (openSlab S : Set (ℝ × R₂)) ⊆ 𝓧 := fun z hz => ⟨Ioo_subset_Icc_self hz.1,mem_univ _⟩
  have b₀ := slab_two_le hm hS₁ h₀
  have b₁ : eLpNorm (slabGradient v) 2 (slab S) ≤ M₁ := slab_two_le hg hS₁ h₁
  letI : (volume : Measure (ℝ × R₂)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hw (u : ℝ × R₂) : HasWeakDeriv volume (openSlab S) [u] v
      (fun z => fderivWithin ℝ v 𝓧 z u) := by
    have h := Sobolev.hasWeakDeriv_of_contDiffOn (μ := volume) (Ω := openSlab S)
      ((hv.mono ho).of_le (by simp)) u
    refine h.congr EventuallyEq.rfl ?_
    filter_upwards [ae_restrict_mem (openSlab S).isOpen.measurableSet] with z hz
    rw [fderivWithin_of_mem_nhds (mem_of_superset ((openSlab S).isOpen.mem_nhds hz) ho)]
  have hx (i : Fin 2) : HasWeakDeriv volume (openSlab S) [(0,axis i)] v
      (fun z => slabGradient v z i) := by
    refine (hw (0,axis i)).congr EventuallyEq.rfl ?_
    filter_upwards [ae_restrict_mem (openSlab S).isOpen.measurableSet] with z hz
    rw [slabGradient_eq hv (ho hz)]
  obtain ⟨u,he,ht,hd⟩ := RealEnergy.of_weak hS ⟨hm,b₀.trans_lt hM₀⟩
    ⟨strip_measurable (slabRate_continuous hS hv),h₂.trans_lt hM₂⟩ ⟨hg,b₁.trans_lt hM₁⟩
      (hw (1,0)) hx
  rw [Sharp.Euclidean.energy_of_ae he,RealEnergy.size,← eLpNorm_congr_ae ht,
    ← eLpNorm_congr_ae hd,← eLpNorm_congr_ae he]
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr hS.le
  have hs := slice_smooth hv h0
  have m₀ : MemLp (fun y => v (0,y)) 2 volume :=
    ⟨hs.continuous.aestronglyMeasurable,(h₀ 0 h0).trans_lt hM₀⟩
  have m₁ : MemLp (classicalGradient fun y => v (0,y)) 2 volume :=
    ⟨(Sobolev.classicalGradient_continuous (hs.of_le (by simp))).aestronglyMeasurable,
      (h₁ 0 h0).trans_lt hM₁⟩
  have hT : Hodge.TimeValue S v u.value := by
    refine ⟨u.value_continuous,?_⟩
    filter_upwards [u.value_joint,Measure.ae_ae_of_ae_prod he] with t h h'
    exact h.trans (EventuallyEq.symm h')
  have hu : u.value 0 = m₀.toLp _ :=
    Lp.ext ((hT.classical hS hv.continuousOn h0).trans m₀.coeFn_toLp.symm)
  rw [hu]
  exact add_le_add (add_le_add (add_le_add h₂ b₁) b₀)
    ((half_classical (hs.of_le (by simp)) m₀ m₁).trans (add_le_add (h₀ 0 h0) (h₁ 0 h0)))

end Curvature.Optical.Alignment
