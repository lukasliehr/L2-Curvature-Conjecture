import Curvature.DivCurl.AmbientJets
import Curvature.DivCurl.Recovery.Absorption

/-!
# The spatial curvature input to intrinsic recovery

For `st:a21-intrinsic-recovery:bounds` solve the Gauss identity for
the intrinsic curvature. Its L² bound uses the zeroth ambient jet
and the fourth norm of the second form. No L² assumption on the
second form enters the estimate.
-/

open Filter Module MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.DivCurl.MaximalVacuum

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o)

set_option maxHeartbeats 600000 in
theorem spatial_curvature_length (p : M) (b : Frame h.spatial p) :
    h.spatial.tensorNorm (h.spatial.jetTensor 0 p) = spatialNorm (curvature h.spatial b) := by
  letI := tangent_finite 𝓘(ℝ,E) p
  rw [tensorNorm_components h.spatial b (h.spatial.jetTensor 0),arrayNorm,
    Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0]
  simp only [Nat.add_zero,sum_tuples_succ,Fintype.sum_subsingleton _ Fin.elim0]
  unfold spatialNorm
  apply congrArg Real.sqrt
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Tensor.components_eq_evaluate,← Tensor.covariant_apply,SmoothMetric.jetTensor,
    LinearEquiv.apply_symm_apply]
  have he : (b.val ∘ (Fin.cons i (Fin.cons j (Fin.cons k (Fin.cons l
      (Fin.elim0 : Fin 0 → Spatial)))) : Fin 4 → Spatial)) =
      ![b.val i,b.val j,b.val k,b.val l] := by
    funext a
    fin_cases a <;> rfl
  exact congrArg (fun v => (h.spatial.jet 0 p v)^2) he

theorem gauss_upper (p : M) :
    h.spatial.tensorNorm (h.spatial.jetTensor 0 p) ≤ h.WLength 0 p + 2 * h.kLength p ^ 2 := by
  obtain ⟨b⟩ := frame_nonempty h.spatial h.spatial_dim p
  have H := (h.components b).1
  let A := spatialBlock (h.ambientArray b)
  let K := h.kBlock b
  have hb : spatialNorm A ≤ h.ambientLength p := by
    rw [h.ambientLength_frame b]
    apply le_of_sq_le_sq _ (spacetimeNorm_nonneg _)
    rw [H.norm_sq]
    exact le_add_of_nonneg_left (by positivity)
  have he : curvature h.spatial b = A + cross₂ K K - cross₁ K K := by
    funext i j k l
    have hh := H.gauss i j k l
    change _ = h.ambientArray b i.succ j.succ k.succ l.succ +
      h.kBlock b i l * h.kBlock b j k - h.kBlock b i k * h.kBlock b j l
    rw [hh]
    ring
  rw [h.spatial_curvature_length p b,he,h.WLength_zero,h.kLength_frame b]
  refine (spatial_sub _ _).trans ((add_le_add (spatial_add _ _) le_rfl).trans ?_)
  rw [(cross_norm K K).1,(cross_norm K K).2]
  change spatialNorm A + blockNorm K * blockNorm K + blockNorm K * blockNorm K ≤
    h.ambientLength p + 2 * blockNorm K ^ 2
  linarith

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E)

set_option maxHeartbeats 600000 in
theorem gauss_l2 :
    h.spatial.tensorLp b 2 univ (h.spatial.jetTensor 0) ≤
      h.WSize b 0 2 + 2 * h.spatial.tensorLp b 4 univ h.kTensor ^ 2 := by
  let μ := h.spatial.spatialVolume b
  let f := fun x => h.kLength x ^ 2
  have hf : Measurable (α := h.spatial.spatialSpace b) f := (h.measurable_kLength b).pow_const _
  have hh : h.spatial.tensorLp b 2 univ (h.spatial.jetTensor 0) ≤
      eLpNorm (h.WLength 0 + (2:ℝ) • f) 2 μ := by
    rw [IsRiemannian.tensorLp,IsRiemannian.scalarLp_univ]
    refine eLpNorm_mono fun p => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ h.spatial.tensorNorm (h.spatial.jetTensor 0 p) from Real.sqrt_nonneg _)]
    exact (h.gauss_upper p).trans (le_abs_self _)
  refine hh.trans ((eLpNorm_add_le (h.measurable_WLength b 0).aestronglyMeasurable
    (hf.aestronglyMeasurable.const_smul (2:ℝ)) (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans_eq ?_)
  rw [eLpNorm_const_smul,Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
    WSize,IsRiemannian.tensorLp,IsRiemannian.scalarLp_univ,IsRiemannian.scalarLp_univ]
  have hs := Sequence.extended_norm_square μ 2 (show h.spatial.spatialSpace b → ℝ from h.kLength)
  rw [show (2:ℝ≥0∞) * 2 = 4 by norm_num] at hs
  exact congrArg (fun z => eLpNorm (h.WLength 0) 2 μ + 2 * z) hs

end Curvature.DivCurl.MaximalVacuum
