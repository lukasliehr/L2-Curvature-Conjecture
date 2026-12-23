import Curvature.LeafInverse.Euclidean.Constant
import Curvature.ProductSlab.Completion
import Curvature.Sobolev.ScalarEnergy

/-!
# Homogeneous representatives on comparable leaves

Lemma `st:simpleconsequencesboot:homogeneous:representative`. The scalar energy space with the
gradient norm is the completion of the compact smooth functions. For a smooth metric comparable to
the Euclidean one it consists of the `L⁶` functions with a square integrable differential, measured
on the leaf. A continuously differentiable function with a square integrable differential is the sum
of a constant and a unique element of the space.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff Topology ENNReal RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open scoped Sobolev.Homogeneous
open Chart (Form)
open Restart.Completed (Elliptic leafVolume length cov arr eLpNorm_length arr_cov memLp_leaf)
open Sobolev (ScalarEnergy HasWeakGradient Gradient classicalGradient S₃ S₃_pos axis)
open Sobolev.Homogeneous (Space DotH1 Test equivalence toCompletion J ι ι_dense)

local notation "E₃" => Angular.Space

section Completion

theorem realize_injective : Function.Injective ScalarEnergy.realize := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx =>
    norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
  have h := ScalarEnergy.norm_realize x
  rw [hx,norm_zero] at h
  linarith [norm_nonneg (J ℝ x)]

/-- The classes of the energy space are those of the gradient completion. -/
def energy : DotH1 ℝ ℝ ≃ₗ[ℝ] ScalarEnergy :=
  (toCompletion ℝ ℝ).trans (LinearEquiv.ofInjective ScalarEnergy.realize.toLinearMap
    realize_injective)

theorem energy_value (u : DotH1 ℝ ℝ) : ScalarEnergy.value (energy u) = u.value :=
  DotH1.value_toCompletion u

theorem energy_gradient (u : DotH1 ℝ ℝ) : ScalarEnergy.gradient (energy u) = u.gradient := rfl

/-- The identity from the gradient norm to the sum norm. -/
def energyL : DotH1 ℝ ℝ →L[ℝ] ScalarEnergy :=
  energy.toLinearMap.mkContinuous (S₃ + 1) fun u => by
    change ‖energy u‖ ≤ _
    rw [ScalarEnergy.norm_eq,energy_value,energy_gradient,DotH1.norm_gradient,add_mul,one_mul]
    exact add_le_add_left u.value_bound _

theorem energyL_apply (u : DotH1 ℝ ℝ) : energyL u = energy u := rfl

/-- The gradient is an isometric embedding of the completion. -/
def gradientL : DotH1 ℝ ℝ →ₗᵢ[ℝ] Sobolev.Homogeneous.Gradients ℝ :=
  (Sobolev.Homogeneous.gradientClosure ℝ ℝ).subtypeₗᵢ.comp
    (equivalence ℝ ℝ).symm.toLinearIsometry

theorem gradientL_apply (u : DotH1 ℝ ℝ) : gradientL u = u.gradient := rfl

/-- The gradient norm on the energy space is a Hilbert norm with inner product `∫ Du · Dv`, for
which the compact smooth functions are dense, and the inclusion into `L⁶` has the constant `S₃`. -/
theorem energy_completion :
    (∀ u : DotH1 ℝ ℝ, ‖u‖ = ‖ScalarEnergy.gradient (energy u)‖) ∧
    (∀ u v : DotH1 ℝ ℝ, ⟪u,v⟫ = ∫ x, ⟪ScalarEnergy.gradient (energy u) x,
      ScalarEnergy.gradient (energy v) x⟫) ∧
    CompleteSpace (DotH1 ℝ ℝ) ∧ DenseRange (testElement ℝ (F := ℝ)) ∧
    (∀ φ : Test ℝ, ScalarEnergy.value (energy (testElement ℝ φ)) =ᵐ[volume] φ) ∧
    S₃ = 4 / √3 ∧
    ∀ u : ScalarEnergy, ‖ScalarEnergy.value u‖ ≤ S₃ * ‖ScalarEnergy.gradient u‖ := by
  refine ⟨fun u => (DotH1.norm_gradient u).symm,fun u v => ?_,inferInstance,?_,fun φ => ?_,rfl,
    ScalarEnergy.value_le⟩
  · exact L2.inner_def (𝕜 := ℝ) u.gradient v.gradient
  · exact (equivalence ℝ ℝ).surjective.denseRange.comp (ι_dense ℝ) (equivalence ℝ ℝ).continuous
  · rw [energy_value]
    exact testElement_value ℝ φ

end Completion

section Leaf

variable {G : E₃ → Form E₃} {lam : ℝ}

theorem weak_congr {f f' : E₃ → ℝ} {q q' : E₃ → Gradient 3 ℝ} (h : HasWeakGradient ⊤ f q)
    (hf : f =ᵐ[volume] f') (hq : q =ᵐ[volume] q') : HasWeakGradient ⊤ f' q' :=
  ⟨h.1.congr (ae_restrict_of_ae hf),fun i => (h.2 i).congr (ae_restrict_of_ae hf)
    (ae_restrict_of_ae (hq.mono fun _ he => congrArg (fun y : Gradient 3 ℝ => y i) he))⟩

/-- A pair of functions represents an element of the energy space and its gradient. -/
theorem energy_mem {f : E₃ → ℝ} {q : E₃ → Gradient 3 ℝ} (hw : HasWeakGradient ⊤ f q)
    (hf : MemLp f 6 volume) (hq : MemLp q 2 volume) : ∃ u : ScalarEnergy,
      ScalarEnergy.value u =ᵐ[volume] f ∧ ScalarEnergy.gradient u =ᵐ[volume] q :=
  ⟨⟨WithLp.toLp 1 (hf.toLp f,hq.toLp q),(ScalarEnergy.mem_iff _ _).mpr
    (weak_congr hw hf.coeFn_toLp.symm hq.coeFn_toLp.symm)⟩,hf.coeFn_toLp,hq.coeFn_toLp⟩

variable (h : ∀ x, Elliptic (G x) lam)

include h in
/-- The gradient norm for `dx` is bounded by the one of the leaf. -/
theorem gradient_memLp {q : E₃ → Gradient 3 ℝ} (hm : AEStronglyMeasurable q volume)
    (hq : eLpNorm (fun x => length (G x) (cov (q x))) 2 (leafVolume G) < ⊤) :
    MemLp q 2 volume := by
  have hb := (eLpNorm_length h (p := 2) (by norm_num) fun x => cov (q x)).2
  simp only [arr_cov] at hb
  exact ⟨hm,hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hq)⟩

include h in
/-- The energy space consists of the `L⁶` classes on the leaf whose weak differential is square
integrable for the metric and the volume of the leaf. -/
theorem leaf_classes (hG : Chart.IsMetricOn G univ) {f : E₃ → ℝ} {q : E₃ → Gradient 3 ℝ} :
    (∃ u : ScalarEnergy, ScalarEnergy.value u =ᵐ[volume] f ∧
      ScalarEnergy.gradient u =ᵐ[volume] q) ↔
    HasWeakGradient ⊤ f q ∧ MemLp f 6 (leafVolume G) ∧
      MemLp (fun x => length (G x) (cov (q x))) 2 (leafVolume G) := by
  constructor
  · rintro ⟨u,hf,hq⟩
    have hq' : MemLp q 2 volume := (Lp.memLp _).ae_eq hq
    refine ⟨weak_congr (ScalarEnergy.weak u) hf hq,
      (memLp_leaf h (by norm_num)).mpr ((Lp.memLp _).ae_eq hf),
      length_measurable hG (cov.continuous.comp_aestronglyMeasurable
        (hq'.1.mono_ac Restart.Completed.leafVolume_ac)),?_⟩
    have hb := (eLpNorm_length h (p := 2) (by norm_num) fun x => cov (q x)).1
    simp only [arr_cov] at hb
    exact hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hq'.2)
  · rintro ⟨hw,hf,hq⟩
    have hi (i : Fin 3) : AEStronglyMeasurable (fun x => q x i) volume :=
      (locallyIntegrableOn_univ.mp (hw.2 i).target).aestronglyMeasurable
    have hm : AEStronglyMeasurable q volume := by
      refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
        (hi i).smul_const (EuclideanSpace.single i (1:ℝ))).congr (.of_forall fun x => ?_)
      ext j
      simp [Pi.single_apply]
    exact energy_mem hw ((memLp_leaf h (by norm_num)).mp hf) (gradient_memLp h hm hq.2)

/-- The leaf norms of an element of the energy space. -/
def leafValue (G : E₃ → Form E₃) (u : ScalarEnergy) : ℝ≥0∞ :=
  eLpNorm (ScalarEnergy.value u) 6 (leafVolume G)

def leafGradient (G : E₃ → Form E₃) (u : ScalarEnergy) : ℝ≥0∞ :=
  eLpNorm (fun x => length (G x) (cov (ScalarEnergy.gradient u x))) 2 (leafVolume G)

theorem leaf_sizes (u : ScalarEnergy) : leafValue G u = valueSize G (energy.symm u) ∧
    leafGradient G u = gradientSize G (energy.symm u) := by
  obtain ⟨v,rfl⟩ := energy.surjective u
  rw [LinearEquiv.symm_apply_apply,leafValue,energy_value,leafGradient,energy_gradient]
  exact ⟨rfl,rfl⟩

include h in
/-- The Sobolev inequality on the leaf with the constant `S₃ Λ^{3/2}`. -/
theorem leaf_sobolev (u : ScalarEnergy) :
    leafValue G u ≤ ENNReal.ofReal (S₃ * lam ^ (3/2:ℝ)) * leafGradient G u := by
  have hp : 0 < lam := (h 0).pos
  rw [(leaf_sizes u).1,(leaf_sizes u).2]
  refine (valueSize_le h _).trans ((mul_le_mul_right (mul_le_mul_right
    (gradientSize_equiv h (energy.symm u)).2 _) _).trans_eq ?_)
  have he : (3 / (2 * (6:ℝ≥0∞).toReal) : ℝ) = 1/4 := by norm_num
  rw [he,← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (Real.rpow_nonneg hp.le _),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hp.le _) S₃_pos.le)]
  congr 2
  rw [mul_right_comm,← Real.rpow_add hp,mul_comm]
  norm_num

include h in
/-- A constant valid for compact smooth functions on the leaf is valid on the energy space. -/
theorem leaf_constant (hG : Chart.IsMetricOn G univ) {K : ℝ}
    (hs : ∀ φ : Test ℝ, eLpNorm φ 6 (leafVolume G) ≤ ENNReal.ofReal K *
      eLpNorm (fun x => length (G x) (fderiv ℝ φ x)) 2 (leafVolume G)) (u : ScalarEnergy) :
    leafValue G u ≤ ENNReal.ofReal K * leafGradient G u := by
  rw [(leaf_sizes u).1,(leaf_sizes u).2]
  exact completion_inequality h hG hs _

/-- A continuously differentiable function with a square integrable gradient is the sum of a
constant and an element of the energy space. -/
theorem euclidean_decomposition {f : E₃ → ℝ} (hf : ContDiff ℝ 1 f)
    (hq : MemLp (classicalGradient f) 2 volume) : ∃ (u : ScalarEnergy) (c : ℝ),
      MemLp (fun x => f x - c) 6 volume ∧ ScalarEnergy.value u =ᵐ[volume] (fun x => f x - c) ∧
        ScalarEnergy.gradient u =ᵐ[volume] classicalGradient f := by
  have hw : HasWeakGradient ⊤ f (classicalGradient f) :=
    ⟨hf.continuous.locallyIntegrable.locallyIntegrableOn _,fun _ =>
      Sobolev.hasWeakDeriv_of_contDiffOn hf.contDiffOn _⟩
  have h₂ : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have h₆ : ENNReal.ofReal (LeafInverse.gain 2) = 6 := by
    rw [show LeafInverse.gain 2 = 6 by unfold LeafInverse.gain; norm_num]
    exact ENNReal.ofReal_ofNat 6
  obtain ⟨c,hc₆,-⟩ := LeafInverse.normalized (by norm_num : (1:ℝ) < 2) (by norm_num) hw
    (by rw [h₂]; exact hq)
  rw [h₆] at hc₆
  have hw' : HasWeakGradient ⊤ (fun x => f x - c) (classicalGradient f) := by
    have hf' : ContDiff ℝ 1 fun x => f x - c := hf.sub contDiff_const
    have he : classicalGradient (fun x => f x - c) = classicalGradient f := by
      funext x
      simp only [classicalGradient,fderiv_sub_const]
    rw [← he]
    exact ⟨hf'.continuous.locallyIntegrable.locallyIntegrableOn _,fun _ =>
      Sobolev.hasWeakDeriv_of_contDiffOn hf'.contDiffOn _⟩
  obtain ⟨u,hu,hg⟩ := energy_mem hw' hc₆ hq
  exact ⟨u,c,hc₆,hu,hg⟩

include h in
/-- A continuously differentiable function whose differential is square integrable on the leaf is
the sum of a constant and an element of the energy space, both unique. The function `f - c` is the
continuously differentiable representative. -/
theorem leaf_decomposition {f : E₃ → ℝ} (hf : ContDiff ℝ 1 f)
    (hd : eLpNorm (fun x => length (G x) (fderiv ℝ f x)) 2 (leafVolume G) < ⊤) :
    ∃! p : ScalarEnergy × ℝ, f =ᵐ[volume] fun x => ScalarEnergy.value p.1 x + p.2 := by
  have hc (x : E₃) : cov (classicalGradient f x) = fderiv ℝ f x :=
    Restart.Completed.cov_arr (fderiv ℝ f x)
  have hq : MemLp (classicalGradient f) 2 volume := gradient_memLp h
    (Sobolev.classicalGradient_continuous hf).aestronglyMeasurable (by simpa only [hc] using hd)
  obtain ⟨u,c,hc₆,hu,-⟩ := euclidean_decomposition hf hq
  refine ⟨(u,c),?_,fun p hp => ?_⟩
  · filter_upwards [hu] with x hx
    rw [hx]
    ring
  · have hp' : MemLp (fun x => f x - p.2) 6 volume := by
      refine (Lp.memLp (ScalarEnergy.value p.1)).ae_eq ?_
      filter_upwards [hp] with x hx
      rw [hx]
      ring
    have he : p.2 = c := LeafInverse.constant_unique (by norm_num) (by norm_num) hp' hc₆
    refine Prod.ext (ScalarEnergy.value_injective (Lp.ext ?_)) he
    filter_upwards [hp,hu] with x hx hx'
    rw [hx',hx,he]
    ring

/-- The representative and the gradient of the element in the decomposition. -/
theorem leaf_representative {f : E₃ → ℝ} (hf : ContDiff ℝ 1 f)
    {u : ScalarEnergy} {c : ℝ} (hu : f =ᵐ[volume] fun x => ScalarEnergy.value u x + c) :
    ContDiff ℝ 1 (fun x => f x - c) ∧ ScalarEnergy.value u =ᵐ[volume] (fun x => f x - c) ∧
      ScalarEnergy.gradient u =ᵐ[volume] classicalGradient f := by
  have hf' : ContDiff ℝ 1 fun x => f x - c := hf.sub contDiff_const
  have he : ScalarEnergy.value u =ᵐ[volume] fun x => f x - c := by
    filter_upwards [hu] with x hx
    rw [hx]
    ring
  refine ⟨hf',he,?_⟩
  have hw : HasWeakGradient ⊤ (fun x => f x - c) (classicalGradient f) := by
    have he : classicalGradient (fun x => f x - c) = classicalGradient f := by
      funext x
      simp only [classicalGradient,fderiv_sub_const]
    rw [← he]
    exact ⟨hf'.continuous.locallyIntegrable.locallyIntegrableOn _,fun _ =>
      Sobolev.hasWeakDeriv_of_contDiffOn hf'.contDiffOn _⟩
  simpa only [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using
    (weak_congr (ScalarEnergy.weak u) he EventuallyEq.rfl).unique hw

end Leaf
end Curvature.ProductSlab
