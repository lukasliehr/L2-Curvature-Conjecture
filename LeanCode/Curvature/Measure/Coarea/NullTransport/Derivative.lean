import Curvature.Connection.Setting.Scalar
import Curvature.Geometry.OpticalCurvature.Trace
import Curvature.Measure.Coarea.Boundary
import Curvature.Measure.Coarea.NullSetting.Expansion

/-!
# Derivatives of the optical generator on a temporal slab

For `sc:coarea:area-transport` and `sc:coarea:ambient-null-adjoint`. Since
`L = -b grad u` for an optical function, the second fundamental form `χ` is
symmetric on the screen, `D_L L = L(log b) L` and `Div L = τ + L(log b)`.
All identities hold at every point, including the caps.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea

section Leibniz

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [IsManifold I ∞ M] {g : BilinearField I M}

/-- The product rule for the connection on a manifold with boundary. -/
theorem connection_smul (hg : SmoothMetric I g) {c : M → ℝ} (hc : SmoothScalar I c)
    {Y : ∀ p : M, TangentSpace I p} (hY : SmoothField I Y) (p : M) (v : TangentSpace I p) :
    hg.vectorDerivative (fun q => c q • Y q) p v =
      mvfderiv I c p v • Y p + c p • hg.vectorDerivative Y p v := by
  obtain ⟨_,A⟩ := hg.representative_spec p
  obtain ⟨Z,D,B⟩ := hY p p A.source
  obtain ⟨f,W,S⟩ := hc p p A.source
  have R : VectorRepresentative I (fun q => c q • Y q) p p (fun y => f y • Z y) (D ∩ W) := by
    refine ⟨B.isOpen.inter S.isOpen,⟨B.mem,S.mem⟩,
      (S.smooth.mono inter_subset_right).smul (B.smooth.mono inter_subset_left),?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (extChartAt I p).surjOn hy.1
    dsimp only
    rw [vectorEntry_apply hx,map_smul,B.eval hx hy.2.1,S.agrees x hx hy.2.2]
  have hf := (S.smooth.contDiffAt (S.isOpen.mem_nhds S.mem)).differentiableAt (by simp)
  have hZ := (B.smooth.contDiffAt (B.isOpen.mem_nhds B.mem)).differentiableAt (by simp)
  have hi := chartD_invertible I A.source
  apply hi.injective
  rw [map_add,map_smul,map_smul,SmoothMetric.vectorDerivative,SmoothMetric.vectorDerivative,
    R.vectorDerivativeInChart_apply A.source,B.vectorDerivativeInChart_apply A.source,
    hi.self_apply_inverse,hi.self_apply_inverse,fderiv_fun_smul hf hZ,
    S.deriv A.source S.mem,← S.agrees p A.source S.mem,← B.eval A.source B.mem]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,map_smul,
    ContinuousLinearMap.comp_apply,smul_add]
  abel

end Leibniz

namespace NullSetting

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u) [IsManifold I ∞ M]

/-- The connection of the ambient metric. -/
abbrev der (h : NullSetting (V := V) I g J t P j u) (Y : ∀ p : M, TangentSpace I p) (p : M) :
    TangentSpace I p →L[ℝ] TangentSpace I p := h.metric.toSmoothMetric.vectorDerivative Y p

include h in
theorem smooth_gradU : SmoothField I (gradient I g u) :=
  smooth_gradient h.metric.toSmoothMetric h.smooth_u

variable (ho : h.Optical)
include ho

theorem L_gradient (p : M) : h.L p = -h.b p • gradient I g u p := by
  rw [h.optical_gradient ho,smul_smul,neg_mul_neg,mul_inv_cancel₀ (h.b_pos p).ne',one_smul]

theorem derivative_L (p : M) (x : TangentSpace I p) : h.der h.L p x =
    -(mvfderiv I h.b p x) • gradient I g u p - h.b p • h.der (gradient I g u) p x := by
  have he : h.L = fun q => (-h.b q) • gradient I g u q := funext fun q => h.L_gradient ho q
  have hd := connection_smul h.metric.toSmoothMetric
    (smooth_neg_scalar h.smooth_b) h.smooth_gradU p x
  have hb : mvfderiv I (-h.b) p x = -(mvfderiv I h.b p x) := by
    rw [mvfderiv_neg]
    rfl
  rw [der,he]
  refine hd.trans ?_
  rw [hb,Pi.neg_apply,neg_smul (h.b p),← sub_eq_add_neg]

/-- The derivative of `L` is symmetric on the kernel of `du`. -/
theorem derivative_symm {p : M} {x y : TangentSpace I p} (hx : mvfderiv I u p x = 0)
    (hy : mvfderiv I u p y = 0) : g p (h.der h.L p x) y = g p (h.der h.L p y) x := by
  have hs := symmetric_gradient h.metric.toSmoothMetric h.smooth_u p x y
  have he (v w : TangentSpace I p) (hw : mvfderiv I u p w = 0) :
      g p (h.der h.L p v) w = -(h.b p * g p (h.der (gradient I g u) p v) w) := by
    rw [h.derivative_L ho,map_sub,sub_apply,map_smul,smul_apply,map_smul,smul_apply,
      h.metric.toSmoothMetric.gradient_pairing,hw,smul_zero,zero_sub,smul_eq_mul]
  rw [he x y hy,he y x hx]
  exact congrArg (fun a => -(h.b p * a)) hs

/-- `χ` is symmetric at all points of the slab. -/
theorem chi_symm (p : M) (x y : TangentSpace I p) : letI := tangent_finite I p
    Curvature.Optical.bilinear (h.chi p) x y = Curvature.Optical.bilinear (h.chi p) y x := by
  letI := tangent_finite I p
  have hq (v : TangentSpace I p) := (h.screen_iff p _).mp ((h.screen_valid p).proj_mem v)
  have he (v w : TangentSpace I p) : Curvature.Optical.bilinear (h.chi p) v w =
      g p (h.der h.L p ((h.screen p).proj v)) ((h.screen p).proj w) := by
    rw [Curvature.Optical.bilinear_apply,chi,Curvature.Optical.Screen.value_projectForm,
      Curvature.Optical.value_bilinear]
    rfl
  rw [he,he]
  exact h.derivative_symm ho (hq x).2 (hq y).2

omit ho in
theorem derivative_null (p : M) (x : TangentSpace I p) : g p (h.der h.L p x) (h.L p) = 0 := by
  have hd := h.metric.toSmoothMetric.pair_deriv h.smooth_L h.smooth_L p x
  have h₀ : (fun q => g q (h.L q) (h.L q)) = fun _ => (0:ℝ) := funext h.L_null
  rw [h₀,mvfderiv_const,zero_apply,h.metric.symm p (h.L p)] at hd
  change (0:ℝ) = g p (h.der h.L p x) (h.L p) + g p (h.der h.L p x) (h.L p) at hd
  linarith

/-- The gradient of an optical function is geodesic. -/
theorem gradient_geodesic (p : M) : h.der (gradient I g u) p (gradient I g u p) = 0 := by
  apply (h.metric.toSmoothMetric.invertible p).injective
  ext y
  have hs := symmetric_gradient h.metric.toSmoothMetric h.smooth_u p (gradient I g u p) y
  have hd := h.metric.toSmoothMetric.pair_deriv h.smooth_gradU h.smooth_gradU p y
  have h₀ : (fun q => g q (gradient I g u q) (gradient I g u q)) = fun _ => (0:ℝ) :=
    funext fun q => (h.optical_iff.mp ho q).1
  rw [h₀,mvfderiv_const,zero_apply,h.metric.symm p (gradient I g u p)] at hd
  change (0:ℝ) = g p (h.der (gradient I g u) p y) (gradient I g u p) +
    g p (h.der (gradient I g u) p y) (gradient I g u p) at hd
  rw [map_zero,zero_apply]
  refine hs.trans ?_
  change g p (h.der (gradient I g u) p y) (gradient I g u p) = 0
  linarith

/-- `D_L L = L(log b) L`. -/
theorem L_geodesic (p : M) : h.der h.L p (h.L p) =
    mvfderiv I (fun q => Real.log (h.b q)) p (h.L p) • h.L p := by
  have hb := (h.b_pos p).ne'
  have hu : h.der (gradient I g u) p (h.L p) = 0 := by
    rw [h.L_gradient ho,map_smul,h.gradient_geodesic ho,smul_zero]
  rw [h.derivative_L ho,hu,smul_zero,sub_zero,h.smooth_b.log_deriv p (h.b_pos p),
    h.optical_gradient ho,smul_smul,neg_mul_neg,mul_comm]

end NullSetting

section Divergence
open NullSetting

variable {E V H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u) [IsManifold I ∞ M]

/-- `Div L = τ + L(log b)`. -/
theorem NullSetting.divergence_L (ho : h.Optical) (p : M) :
    divergence h.metric.toSmoothMetric h.L p =
    h.tau p + mvfderiv I (fun q => Real.log (h.b q)) p (h.L p) := by
  letI := tangent_finite I p
  obtain ⟨e,he⟩ := (h.screen_valid p).ortho
  let D := h.der h.L p
  have hN := h.derivative_null p (h.N p)
  have hT := h.derivative_null p (h.T p)
  have hL := h.L_geodesic ho p
  have hs : D (h.T p) + D (h.N p) =
      mvfderiv I (fun q => Real.log (h.b q)) p (h.L p) • h.L p := by
    rw [← hL,← map_add]
    rfl
  have hu : g p (h.L p) (h.N p) = 1 := by
    rw [L,map_add,add_apply,h.N_perp,h.N_unit,zero_add]
  have h₁ := congrArg (fun v => g p v (h.N p)) hs
  simp only [map_add,map_smul,add_apply,smul_apply,hu,smul_eq_mul,mul_one] at h₁
  have h₂ (v : TangentSpace I p) (hv : g p (D v) (h.L p) = 0) :
      g p (D v) (h.T p) = -g p (D v) (h.N p) := by
    rw [L,map_add] at hv
    linarith
  have ht : divergence h.metric.toSmoothMetric h.L p =
      -g p (D (h.T p)) (h.T p) + g p (D (h.N p)) (h.N p) + ∑ i, g p (D (e i)) (e i) :=
    (h.screen_valid p).signed_trace he D.toLinearMap
  rw [ht,h.tau_sum p he,h₂ _ hT]
  change - -g p (D (h.T p)) (h.N p) + g p (D (h.N p)) (h.N p) + _ = _
  rw [neg_neg,h₁,add_comm]

end Divergence
end Curvature.Coarea
