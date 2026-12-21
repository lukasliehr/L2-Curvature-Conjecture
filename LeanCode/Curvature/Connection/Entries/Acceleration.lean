import Curvature.Connection.Entries.Boosts

/-!
# Acceleration and the lapse gradient

Lemma 37.3 (`st:connection:entries`), part (d). Differentiate the product
of the positive lapse with the clock derivative of the unit normal.
No parametrization by the normal flow is required.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

namespace Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

include C in
theorem lapse_smooth : SmoothScalar I (lapse I g t) :=
  C.metric.smooth_lapse C.clock C.timelike

theorem clock_normal (p : M) : lapse I g t p * C.T t p = 1 := by
  have h := C.metric.normalVelocity_clock (C.timelike p)
  rw [normalVelocity, map_smul, smul_eq_mul, ← C.e_zero] at h
  exact h

theorem clock_bracket (i : Fin 3) (p : M) :
    C.a i p = lapse I g t p * D I
      (bracket C.metric.toSmoothMetric (C.e 0) (C.e i.succ)) t p := by
  let V := bracket C.metric.toSmoothMetric (C.e 0) (C.e i.succ)
  have he : g p (V p) (C.e 0 p) = -C.a i p := by
    have h := (C.temporal_boost i p).2.2
    rw [A, C.lower_Aform] at h
    unfold V
    rw [bracket, map_sub, sub_apply, h, C.e_zero,
      C.derivative_normal, sub_zero]
  rw [C.metric.symm, C.e_zero, normal, map_smul, smul_apply, smul_eq_mul,
    C.metric.gradient_pairing, neg_mul, neg_inj] at he
  exact he.symm

theorem acceleration_log (i : Fin 3) (p : M) :
    C.a i p = C.d (fun z => Real.log (lapse I g t z)) p i := by
  let n := lapse I g t
  let v := C.e i.succ p
  have hn := C.lapse_smooth
  have ht : SmoothScalar I (C.T t) := C.clock.directional (C.smooth 0)
  have hpos := lapse_pos (C.timelike p)
  have ht' : C.T t p = (n p)⁻¹ := by
    exact (eq_inv_of_mul_eq_one_right (C.clock_normal p))
  have he : (fun q => n q * C.T t q) = fun _ => 1 := funext C.clock_normal
  have h := congrArg (fun u : M → ℝ => mvfderiv I u p v) he
  rw [mvfderiv_fun_mul (hn.mdifferentiable p) (ht.mdifferentiable p), add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, mvfderiv_const, zero_apply, ht'] at h
  have hz : D I (C.e i.succ) t = fun _ => 0 := funext (C.e_clock i)
  rw [C.clock_bracket, bracket_action (X := C.e 0) (Y := C.e i.succ) _ (C.smooth 0) (C.smooth i.succ) C.clock,
    operatorComm, hz, show D I (C.e 0) (fun _ => 0) p = 0 by rw [D, mvfderiv_const, zero_apply],
    d, D, D, hn.log_deriv p hpos]
  change n p * (0 - mvfderiv I (C.T t) p v) = (n p)⁻¹ * mvfderiv I n p v
  linarith only [h]

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Level I J t s j)

include C L in
theorem acceleration_gradient (p : N) :
    C.acceleration (j p) = mfderiv J I j p
      (gradient J (inducedField J I j g) (fun q => Real.log (lapse I g t (j q))) p) := by
  let f := fun z => Real.log (lapse I g t z)
  let a := Level.project J j g p (C.acceleration (j p))
  have he : mfderiv J I j p a = C.acceleration (j p) := by
    apply Level.project_tangent (C.spatial L).toSmoothMetric
    rw [L.tangent C.metric.toSmoothMetric C.clock C.timelike C.dim]
    exact C.acceleration_tangent _
  rw [← he]
  apply congrArg (mfderiv J I j p)
  apply (C.spatial L).nondegenerate p
  apply ContinuousLinearMap.coe_injective
  apply (C.leafFrame L p).ext
  intro i
  change inducedField J I j g p a (C.leafFrame L p i) =
    inducedField J I j g p (gradient J (inducedField J I j g) (f ∘ j) p) (C.leafFrame L p i)
  rw [C.leafFrame_apply L, (C.spatial L).gradient_pairing,
    inducedField_apply, he, C.push_leafE L]
  have hf : SmoothScalar I f := C.lapse_smooth.log (fun q => lapse_pos (C.timelike q))
  have h := mfderiv_comp_apply p (hf.mdifferentiable (j p))
    (L.smooth.mdifferentiable (by simp) p) (C.leafE J j i p)
  rw [C.push_leafE L] at h
  exact (C.acceleration_log i (j p)).trans h.symm

end Setting
end Curvature.Connection
