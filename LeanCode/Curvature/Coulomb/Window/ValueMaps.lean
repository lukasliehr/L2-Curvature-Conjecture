import Curvature.Coulomb.Window.Approximation
import Curvature.Einstein.EndClass

/-!
# Linear maps of the values

For `st:fd042-1:connection-bounds` and the Coulomb gauge on later slices. The inner product of
`so(3)` is that of the matrices. A field of matrices with skew values is therefore the same as a
field with values in `so(3)`. A bounded linear map of the value spaces commutes with the weak
covariant derivative and preserves all spaces on a slice, and an isometry preserves the norms.
-/

open Filter MeasureTheory Set Module Manifold IsManifold Function Bundle
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Sobolev (HasWeakDeriv axis)
open Sequence.Bundle (length_nonneg)

local notation "I" => 𝓘(ℝ, X)

variable {M V W : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {i : ℕ} {g : BilinearField I M}

omit [IsManifold I ∞ M] in
/-- A linear map applied to the values of a field. -/
def mapValues (T : V →L[ℝ] W) (U : Field M V i) : Field M W i := fun x =>
  T.toLinearMap.compMultilinearMap (U x)

omit [IsManifold I ∞ M] in
@[simp] theorem mapValues_apply (T : V →L[ℝ] W) (U : Field M V i) (x : M)
    (w : Fin i → TangentSpace I x) : mapValues T U x w = T (U x w) := rfl

omit [IsManifold I ∞ M] in
theorem mapValues_function (T : V →L[ℝ] W) (v : M → V) :
    mapValues T (function v) = function (T ∘ v) := rfl

omit [IsManifold I ∞ M] in
theorem entry_mapValues (T : V →L[ℝ] W) (U : Field M V i) (χ : OpenPartialHomeomorph M X)
    (J : Fin i → Fin 3) : entry χ (mapValues T U) J = T ∘ entry χ U J := rfl

omit [IsManifold I ∞ M] in
theorem slots_mapValues (T : V →L[ℝ] W) (U : Field M V i) (χ : OpenPartialHomeomorph M X)
    (a : Fin 3) (J : Fin i → Fin 3) (y : X) :
    slots g χ (mapValues T U) a J y = T (slots g χ U a J y) := by
  simp only [slots,map_sum,map_smul]
  rfl

omit [IsManifold I ∞ M] in
theorem mapValues_sub (T : V →L[ℝ] W) (U U' : Field M V i) :
    mapValues T (U - U') = mapValues T U - mapValues T U' :=
  funext fun _ => MultilinearMap.ext fun _ => map_sub T _ _

omit [IsManifold I ∞ M] in
theorem WeakCov.mapValues [CompleteSpace V] [CompleteSpace W] {U : Field M V i}
    {U' : Field M V (i+1)} (h : WeakCov g U U') (T : V →L[ℝ] W) :
    WeakCov g (mapValues T U) (mapValues T U') := by
  intro χ hχ a J
  refine (Sobolev.HasWeakDeriv.postcomp (h χ hχ a J) T).congr .rfl (.of_forall fun y => ?_)
  exact (map_add T _ _).trans (congrArg (_ + ·) (slots_mapValues T U χ a J y).symm)

omit [IsManifold I ∞ M] in
theorem LocalSobolev.mapValues [CompleteSpace V] [CompleteSpace W] {m : ℕ} {U : Field M V i}
    (h : LocalSobolev m U) (T : V →L[ℝ] W) : LocalSobolev m (mapValues T U) :=
  fun χ hχ J => (h χ hχ J).linear T

theorem Smooth.mapValues {U : Field M V i} (h : Smooth U) (T : V →L[ℝ] W) :
    Smooth (mapValues T U) := by
  refine ⟨fun S hS ho Y hY p hp => contMDiffWithinAt_section.mpr ?_⟩
  have hh := h.regular S hS ho Y hY p hp
  rw [contMDiffWithinAt_section] at hh
  exact T.contDiff.contMDiff.contMDiffAt.comp_contMDiffWithinAt p hh

/-- The classical covariant derivative commutes with a linear map of the values. -/
theorem cov_mapValues (hg : SmoothMetric I g) {U : Field M V i} (h : Smooth U) (T : V →L[ℝ] W) :
    cov hg (mapValues T U) = mapValues T (cov hg U) := by
  funext x
  let χ := chartAt X x
  have hχ : χ ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas x
  have hx : x ∈ χ.source := mem_chart_source X x
  have hy : χ x ∈ χ.target := χ.map_source hx
  have hh : cov hg (mapValues T U) (χ.symm (χ x)) = mapValues T (cov hg U) (χ.symm (χ x)) := by
    refine entry_ext hχ hy fun J => ?_
    have h₁ := (h.mapValues T).entry_cov hg hχ (J 0) (Fin.tail J) hy
    have h₂ := h.entry_cov hg hχ (J 0) (Fin.tail J) hy
    have hd : HasFDerivAt (entry χ U (Fin.tail J)) (fderiv ℝ (entry χ U (Fin.tail J)) (χ x))
        (χ x) := (((h.entries hχ (Fin.tail J)).contDiffAt
          (χ.open_target.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    rw [entry_mapValues,(T.hasFDerivAt.comp (χ x) hd).fderiv,ContinuousLinearMap.comp_apply,← h₂,
      map_add,slots_mapValues,Fin.cons_self_tail] at h₁
    exact add_right_cancel h₁
  rwa [χ.left_inv hx] at hh

variable (hg : IsRiemannian I g)

theorem length_mapValues_le (T : V →L[ℝ] W) (U : Field M V i) (x : M) :
    length hg (mapValues T U) x ≤ ‖T‖ * length hg U x := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (length_nonneg hg _ _))
  have hb := Sequence.Bundle.frame_ortho hg x
  rw [mul_pow,Sequence.Bundle.length_sq hg hb,Sequence.Bundle.length_sq hg hb,Finset.mul_sum]
  refine Finset.sum_le_sum fun J _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2

/-- An isometry of the values preserves the lengths. -/
theorem length_isometry (T : V →ₗᵢ[ℝ] W) (U : Field M V i) :
    length hg (mapValues T.toContinuousLinearMap U) = length hg U := by
  funext x
  have hb := Sequence.Bundle.frame_ortho hg x
  refine (sq_eq_sq₀ (length_nonneg hg _ _) (length_nonneg hg _ _)).mp ?_
  rw [Sequence.Bundle.length_sq hg hb,Sequence.Bundle.length_sq hg hb]
  exact Finset.sum_congr rfl fun J _ => congrArg (· ^ 2) (T.norm_map _)

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {p : ℝ≥0∞}

theorem norm_mapValues_le (T : V →L[ℝ] W) (U : Field M V i) :
    eLpNorm (length hg (mapValues T U)) p (volumeMeasure hg) ≤
      ENNReal.ofReal ‖T‖ * eLpNorm (length hg U) p (volumeMeasure hg) :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => by
    rw [Real.norm_of_nonneg (length_nonneg hg _ _),Real.norm_of_nonneg (length_nonneg hg _ _)]
    exact length_mapValues_le hg T U x) p

theorem size_isometry (T : V →ₗᵢ[ℝ] W) (U : Field M V i) :
    size hg p (mapValues T.toContinuousLinearMap U) = size hg p U := by
  rw [size,size,length_isometry]

variable {hg}

theorem Mem.mapValues {U : Field M V i} (h : Mem hg p U) (T : V →L[ℝ] W) :
    Mem hg p (mapValues T U) where
  borel χ hχ J := T.continuous.comp_aestronglyMeasurable (h.borel χ hχ J)
  finite := (norm_mapValues_le hg T U).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.finite)

variable [CompleteSpace V] [CompleteSpace W]

theorem IsH1.mapValues {F : Field M V 1} {G : Field M V 2} (h : IsH1 hg F G) (T : V →L[ℝ] W) :
    IsH1 hg (mapValues T F) (mapValues T G) :=
  ⟨h.value.mapValues T,h.derivative.mapValues T,h.weak.mapValues T⟩

theorem IsY.mapValues {v : M → V} {w : Field M V 1} {h : Field M V 2} (hv : IsY hg v w h)
    (T : V →L[ℝ] W) : IsY hg (T ∘ v) (mapValues T w) (mapValues T h) where
  value := hv.value.continuousLinearMap_comp T
  regular := hv.regular.mapValues T
  differential := hv.differential.mapValues T
  hessian := hv.hessian.mapValues T
  weak := hv.weak.mapValues T
  weak_second := hv.weak_second.mapValues T

omit [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [CompleteSpace V] [CompleteSpace W] in
theorem differential_mapValues (T : V →L[ℝ] W) {v : M → V} (hv : ContMDiff I 𝓘(ℝ, V) ∞ v) :
    differential (T ∘ v) = mapValues T (differential v) := by
  funext x
  refine MultilinearMap.ext fun w => ?_
  have h := (T.contDiff.contMDiff (n := ∞)).contMDiffAt.mdifferentiableAt (x := v x) (by simp)
  have hc := mfderiv_comp x h ((hv x).mdifferentiableAt (by simp))
  have ht : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) T (v x) = T := by
    rw [mfderiv_eq_fderiv,T.fderiv]
  rw [ht] at hc
  exact DFunLike.congr_fun hc (w 0)

/-- A linear map of the values maps `X_g(V)` to `X_g(W)`. -/
theorem IsX.mapValues {v : M → V} {w : Field M V 1} {h : Field M V 2} (hv : IsX hg v w h)
    (T : V →L[ℝ] W) : IsX hg (T ∘ v) (mapValues T w) (mapValues T h) where
  toIsY := hv.toIsY.mapValues T
  approx := by
    obtain ⟨φ,hφ⟩ := hv.approx
    let ψ : ℕ → Tests M W := fun n => ⟨T ∘ (φ n).val,
      T.contDiff.contMDiff.comp (Tests.smooth (φ n)),
      (Tests.compact (φ n)).comp_left (map_zero T)⟩
    have hm := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖T‖) hφ
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hm
    refine ⟨ψ,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
      (fun _ => zero_le) fun n => ?_⟩
    have hd := differential_mapValues T (Tests.smooth (φ n))
    have hs : Smooth (differential (φ n).val) := by
      rw [← differential_eq hg.toSmoothMetric (Tests.smooth (φ n))]
      exact (smooth_function.mpr (Tests.smooth (φ n))).derivative hg.toSmoothMetric
    change eLpNorm (T ∘ v - T ∘ (φ n).val) 6 _ +
      eLpNorm (length hg (Coulomb.mapValues T w - differential (T ∘ (φ n).val))) 2 _ +
      eLpNorm (length hg (Coulomb.mapValues T h -
        cov hg.toSmoothMetric (differential (T ∘ (φ n).val)))) 2 _ ≤ _
    rw [hd,cov_mapValues hg.toSmoothMetric hs T,← mapValues_sub,← mapValues_sub,mul_add,mul_add]
    refine add_le_add (add_le_add ?_ (norm_mapValues_le hg T _)) (norm_mapValues_le hg T _)
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) 6
    change ‖T (v x) - T ((φ n).val x)‖ ≤ ‖T‖ * ‖v x - (φ n).val x‖
    rw [← map_sub]
    exact T.le_opNorm _

section Subspace

omit [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [CompleteSpace V] in
/-- A field with values in a subspace is recovered from its projection to the subspace. -/
theorem mapValues_projection (S : Submodule ℝ V) [S.HasOrthogonalProjection] {U : Field M V i}
    (h : ∀ x w, U x w ∈ S) :
    mapValues S.subtypeL (mapValues S.orthogonalProjectionOnto U) = U :=
  funext fun x => MultilinearMap.ext fun w =>
    congrArg Subtype.val (S.orthogonalProjectionOnto_mem_subspace_eq_self ⟨U x w,h x w⟩)

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [CompleteSpace V] in
/-- The projection to a subspace does not change the lengths of a field with values there. -/
theorem length_projection (hg : IsRiemannian I g) (S : Submodule ℝ V) [S.HasOrthogonalProjection]
    {U : Field M V i} (h : ∀ x w, U x w ∈ S) :
    length hg (mapValues S.orthogonalProjectionOnto U) = length hg U := by
  conv_rhs => rw [← mapValues_projection S h]
  exact (length_isometry hg S.subtypeₗᵢ _).symm

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [CompleteSpace V] in
/-- The covariant derivative of a field with values in a subspace has values there. -/
theorem cov_mem (hg : SmoothMetric I g) (S : Submodule ℝ V) [S.HasOrthogonalProjection]
    {U : Field M V i} (hU : Smooth U) (h : ∀ x w, U x w ∈ S) (x : M)
    (w : Fin (i+1) → TangentSpace I x) : cov hg U x w ∈ S := by
  rw [← mapValues_projection S h,cov_mapValues hg (hU.mapValues _)]
  exact (cov hg (Coulomb.mapValues S.orthogonalProjectionOnto U) x w).property

end Subspace

section Skew

open scoped Matrix.Norms.Frobenius

/-- The part of a field of matrices with values in `so(3)`. -/
def skewValues (U : Field M Mat₃ i) : Field M Skew₃ i :=
  mapValues Skew₃.orthogonalProjectionOnto U

variable {U : Field M Mat₃ i}

omit [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem skewValues_coe (h : ∀ x w, U x w ∈ Skew₃) (x : M) (w : Fin i → TangentSpace I x) :
    (skewValues U x w : Mat₃) = U x w :=
  congrArg Subtype.val (Skew₃.orthogonalProjectionOnto_mem_subspace_eq_self ⟨U x w,h x w⟩)

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem length_skewValues (hg : IsRiemannian I g) (h : ∀ x w, U x w ∈ Skew₃) :
    length hg (skewValues U) = length hg U := length_projection hg Skew₃ h

end Skew

end Curvature.Coulomb
