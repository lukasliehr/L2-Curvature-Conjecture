import Curvature.Optical.Cylinder.Koszul
import Curvature.Connection.Setting.Scalar

/-!
# Acceleration of the slice normal at the boundary

For `st:first-optical:cylinder` differentiate the product of the lapse
and the clock gradient. The symmetry of its Hessian removes the
derivative in the normal direction. No normal flow is needed and time
faces are allowed.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Topology Manifold
noncomputable section
namespace Curvature.Optical.Cylinder

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ} {Y : ∀ p : M, TangentSpace I p}

open Coarea

theorem derivative_smul (hg : SmoothMetric I g) (ha : HasChartExtensions I I (id : M → M))
    {c : M → ℝ} (hc : SmoothScalar I c) (hY : SmoothField I Y) (p : M) (V : TangentSpace I p) :
    hg.vectorDerivative (fun q => c q • Y q) p V =
      mvfderiv I c p V • Y p + c p • hg.vectorDerivative Y p V := by
  obtain ⟨U,hU⟩ := hg.representative_spec p
  obtain ⟨P,W,hP⟩ := hY p p hU.source
  obtain ⟨v,O,hv⟩ := hc p p hU.source
  have hS : VectorRepresentative I (fun q => c q • Y q) p p (fun y => v y • P y) (O ∩ W) := by
    refine ⟨hv.isOpen.inter hP.isOpen,⟨hv.mem,hP.mem⟩,
      (hv.smooth.mono inter_subset_left).smul (hP.smooth.mono inter_subset_right),?_⟩
    intro y hy
    obtain ⟨q,hq,rfl⟩ := (extChartAt I p).surjOn hy.1
    dsimp only
    rw [vectorEntry_apply hq,map_smul,hP.eval hq hy.2.2,hv.agrees q hq hy.2.1]
  have h₁ : DifferentiableAt ℝ v (extChartAt I p p) :=
    (hv.smooth.contDiffAt (hv.isOpen.mem_nhds hv.mem)).differentiableAt (by simp)
  have h₂ : DifferentiableAt ℝ P (extChartAt I p p) :=
    (hP.smooth.contDiffAt (hP.isOpen.mem_nhds hP.mem)).differentiableAt (by simp)
  have hs : SmoothField I (fun q => c q • Y q) := smooth_smul_field hc hY
  apply (chartD_invertible I hU.source).injective
  rw [hg.vectorDerivative_eval (X := fun q => c q • Y q) ha hs hU hS]
  simp only [map_add,map_smul]
  rw [hg.vectorDerivative_eval ha hY hU hP,fderiv_fun_smul h₁ h₂,hv.deriv hU.source hv.mem,
    ← hP.eval hU.source hP.mem,hv.agrees p hU.source hv.mem]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_add,
    ContinuousLinearMap.comp_apply]
  abel

/-- The acceleration of the unit normal is the gradient of the logarithm of the lapse. -/
theorem normal_acceleration (hg : IsLorentzian I g) (ha : HasChartExtensions I I (id : M → M))
    (ht : SmoothScalar I t) (hn : ∀ p, clockSquare I g t p < 0) (p : M)
    {W : TangentSpace I p} (hW : mvfderiv I t p W = 0) :
    g p (hg.vectorDerivative (normal I g t) p (normal I g t p)) W =
      mvfderiv I (Real.log ∘ lapse I g t) p W := by
  have hm := hg.toSmoothMetric
  let T := normal I g t
  let G := gradient I g t
  let c := fun q => -lapse I g t q
  have hG : SmoothField I G := Coarea.smooth_gradient hm ht
  have hT : SmoothField I T := hm.smooth_normal ht hn
  have hl : SmoothScalar I (lapse I g t) := hm.smooth_lapse ht hn
  have hc : SmoothScalar I c := smooth_neg_scalar hl
  have hd (V : TangentSpace I p) : hm.vectorDerivative T p V =
      mvfderiv I c p V • G p + c p • hm.vectorDerivative G p V :=
    derivative_smul hm ha hc hG p V
  have hu (V : TangentSpace I p) : g p (hm.vectorDerivative T p V) (T p) = 0 := by
    have h := hm.pair_deriv hT hT p V
    rw [show (fun q => g q (T q) (T q)) = fun _ => -1 from funext fun q => normal_unit (hn q),
      mvfderiv_const,zero_apply,hg.symm p (T p)] at h
    linarith
  have hGW : g p (G p) W = 0 := (hm.gradient_pairing _ _ _).trans hW
  have hGT : g p (G p) (T p) = (lapse I g t p)⁻¹ := by
    have h := hm.normalVelocity_clock (hn p)
    rw [normalVelocity,map_smul,smul_eq_mul] at h
    rw [hm.gradient_pairing]
    exact eq_inv_of_mul_eq_one_right h
  have hcW : mvfderiv I c p W = -mvfderiv I (lapse I g t) p W := by
    rw [show c = -(lapse I g t) from rfl,mvfderiv_neg]
    rfl
  have h := hu W
  rw [hd,map_add,add_apply,map_smul,smul_apply,map_smul,smul_apply,hGT,
    Coarea.symmetric_gradient hm ht p W,hcW] at h
  change g p (hm.vectorDerivative T p (T p)) W = _
  rw [hd,map_add,add_apply,map_smul,smul_apply,hGW,smul_zero,zero_add,map_smul,smul_apply]
  have hlog := hl.log_deriv p (lapse_pos (hn p)) W
  change _ = mvfderiv I (fun z => Real.log (lapse I g t z)) p W
  rw [hlog]
  simp only [smul_eq_mul] at h ⊢
  linarith

end Curvature.Optical.Cylinder
