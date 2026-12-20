import Curvature.Weighted.Spaces
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Components and the weighted norm

Definition 5.8, `st:weighted:spaces`. Orthonormal coordinates commute with
the actual weak test integrals. Reconstruction and uniqueness show that a
change of orthonormal basis does not affect the classes or their norms.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Distributions

noncomputable section

namespace Curvature.Weighted

variable {ι 𝕜 E : Type*} [Fintype ι] [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (b : OrthonormalBasis ι 𝕜 E) {Ω : Region} {α : Index} {s : ℕ} {δ : ℝ} {f g : X → E}

/-- A real continuous linear projection, also for complex-valued fields. -/
def coordinate (i : ι) : E →L[ℝ] 𝕜 :=
  ((EuclideanSpace.proj i).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ

theorem coordinate_apply (i : ι) (v : E) : coordinate b i v = b.repr v i := rfl

theorem coordinate_norm_sq (v : E) : ‖v‖ ^ 2 = ∑ i, ‖coordinate b i v‖ ^ 2 :=
  (congrArg (· ^ 2) (b.repr.norm_map v)).symm.trans (PiLp.norm_sq_eq_of_L2 _ _)

theorem localL2_iff_coordinates :
    LocalL2 Ω f ↔ ∀ i, LocalL2 Ω (fun x => coordinate b i (f x)) := by
  constructor
  · intro h i C hC hc
    exact (h C hC hc).continuousLinearMap_comp (coordinate b i)
  · intro h C hC hc
    let L (i : ι) := (ContinuousLinearMap.id ℝ 𝕜).smulRight (b i)
    have hm := memLp_finsetSum (μ := volume.restrict C) (p := 2)
      (f := fun i x => L i (coordinate b i (f x))) Finset.univ
      (fun i _ => (h i C hC hc).continuousLinearMap_comp (L i))
    exact hm.ae_eq (.of_forall fun x => b.sum_repr (f x))

variable [CompleteSpace E]

private theorem coordinate_integral (i : ι) (hf : LocalL2 Ω f) (φ : 𝓓(Ω, ℝ)) :
    coordinate b i (∫ x, φ x • f x) = ∫ x, φ x • coordinate b i (f x) := by
  rw [← (coordinate b i).integral_comp_comm (Sobolev.integrable_test_smul hf.locallyIntegrable φ)]
  simp only [map_smul]

theorem weak_iff_coordinates (hf : LocalL2 Ω f) (hg : LocalL2 Ω g) :
    Sobolev.HasWeakPartial Ω α f g ↔ ∀ i, Sobolev.HasWeakPartial Ω α
      (fun x => coordinate b i (f x)) (fun x => coordinate b i (g x)) := by
  constructor
  · intro h i
    refine ⟨((localL2_iff_coordinates b).mp hf i).locallyIntegrable,
      ((localL2_iff_coordinates b).mp hg i).locallyIntegrable, fun φ => ?_⟩
    rw [← coordinate_integral b i hg, ← coordinate_integral b i hf,
      Sobolev.HasWeakDeriv.equation h, map_smul]
  · intro h
    refine ⟨hf.locallyIntegrable, hg.locallyIntegrable, fun φ => ?_⟩
    apply b.repr.injective
    refine PiLp.ext fun i => ?_
    rw [← coordinate_apply, ← coordinate_apply, map_smul, coordinate_integral b i hg,
      coordinate_integral b i hf]
    exact Sobolev.HasWeakDeriv.equation (h i) φ

theorem localSobolev_iff_coordinates :
    LocalSobolev Ω s f ↔ ∀ i, LocalSobolev Ω s (fun x => coordinate b i (f x)) := by
  classical
  constructor
  · intro h i
    refine ⟨(localL2_iff_coordinates b).mp h.localL2 i, fun α => ?_⟩
    have hu := h.derivative_local α
    exact ⟨_, (localL2_iff_coordinates b).mp hu i,
      (weak_iff_coordinates b h.localL2 hu).mp (h.weak α) i⟩
  · intro h
    have hf := (localL2_iff_coordinates b).mpr (fun i => (h i).localL2)
    refine ⟨hf, fun α => ?_⟩
    choose v hv hd using fun i => (h i).exists_deriv α
    let g : X → E := fun x => b.repr.symm (WithLp.toLp 2 fun i => v i x)
    have he (i : ι) : (fun x => coordinate b i (g x)) = v i := by
      funext x
      simp only [coordinate_apply, g, LinearIsometryEquiv.apply_symm_apply]
    have hg : LocalL2 Ω g := (localL2_iff_coordinates b).mpr fun i => by rw [he]; exact hv i
    refine ⟨g, hg, (weak_iff_coordinates b hf hg).mpr fun i => ?_⟩
    rw [he]
    exact hd i

theorem derivative_coordinate (hf : LocalSobolev Ω s f) (α : JetIndex s) (i : ι) :
    derivative Ω α.val (fun x => coordinate b i (f x)) =ᵐ[vol Ω]
      fun x => coordinate b i (derivative Ω α.val f x) :=
  derivative_unique ((weak_iff_coordinates b hf.localL2 (hf.derivative_local α)).mp (hf.weak α) i)

theorem weighted_coordinate (hf : LocalSobolev Ω s f) (α : JetIndex s) (i : ι) :
    weightedPartial Ω δ α.val (fun x => coordinate b i (f x)) =ᵐ[vol Ω]
      fun x => coordinate b i (weightedPartial Ω δ α.val f x) := by
  filter_upwards [derivative_coordinate b hf α i] with x hx
  simp only [weightedPartial, hx, map_smul]

omit [CompleteSpace E] in
theorem eLpNorm_sq_coordinates (hf : AEStronglyMeasurable f (vol Ω)) :
    eLpNorm f 2 (vol Ω) ^ 2 =
      ∑ i, eLpNorm (fun x => coordinate b i (f x)) 2 (vol Ω) ^ 2 := by
  simp only [eLpNorm_two_sq]
  have hm (i : ι) : AEMeasurable (fun x => ‖coordinate b i (f x)‖ₑ ^ 2) (vol Ω) :=
    ((coordinate b i).continuous.comp_aestronglyMeasurable hf).enorm.pow_const _
  rw [← lintegral_finsetSum' _ (fun i _ => hm i)]
  apply lintegral_congr
  intro x
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), coordinate_norm_sq b,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem normSq_coordinates (hf : LocalSobolev Ω s f) (δ : ℝ) :
    normSq Ω s δ f = ∑ i, normSq Ω s δ (fun x => coordinate b i (f x)) := by
  unfold normSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [eLpNorm_sq_coordinates b (hf.weighted_measurable α)]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (· ^ 2) (eLpNorm_congr_ae (weighted_coordinate b hf α i).symm)

theorem memWeighted_iff_coordinates :
    MemWeighted Ω s δ f ↔ ∀ i, MemWeighted Ω s δ (fun x => coordinate b i (f x)) := by
  have he (hf : LocalSobolev Ω s f) : weightedNorm Ω s δ f < ⊤ ↔
      ∀ i, weightedNorm Ω s δ (fun x => coordinate b i (f x)) < ⊤ := by
    simp only [weightedNorm, ENNReal.rpow_lt_top_iff_of_pos
      (by positivity : 0 < (1 / 2 : ℝ)), normSq_coordinates b hf, ENNReal.sum_lt_top,
      Finset.mem_univ, forall_const]
  constructor
  · intro h i
    exact ⟨(localSobolev_iff_coordinates b).mp h.1 i, (he h.1).mp h.2 i⟩
  · intro h
    have hf := (localSobolev_iff_coordinates b).mpr (fun i => (h i).1)
    exact ⟨hf, (he hf).mpr fun i => (h i).2⟩

end Curvature.Weighted
