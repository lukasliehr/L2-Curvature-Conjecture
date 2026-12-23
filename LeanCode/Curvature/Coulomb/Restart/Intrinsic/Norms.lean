import Curvature.Coulomb.Restart.Intrinsic.Array
import Curvature.Coulomb.Window.Approximation
import Curvature.Coulomb.Window.LengthProducts
import Curvature.Sequence.Holder

/-!
# Frame derivatives and the intrinsic norm

Lemma `st:coulomb-restart:intrinsic`. The Sobolev inequality for the array `A` on a complete leaf
with (S) and the pointwise bounds `|Γ| ≤ |A|`, `|∇Γ| ≤ |dA| + |A|²` give the external `H¹` norm of
the rotational one-form. The product is bounded by Hölder's inequality `2 = 3, 6` and
interpolation of `L³` between `L²` and `L⁶`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Restart

open Connection (Level Setting)
open Harmonic (X volumeMeasure)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)
variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ, X) ∞ N]
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N] [T2Space N]
    {s : ℝ} {j : N → M} (L : Level I 𝓘(ℝ, X) t s j)

omit [T2Space N] in
theorem mem_of_smooth {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {i : ℕ}
    {h : BilinearField 𝓘(ℝ, X) N} {hg : IsRiemannian 𝓘(ℝ, X) h} {U : Field N V i} (hU : Smooth U)
    {p : ℝ≥0∞} (hf : eLpNorm (length hg U) p (volumeMeasure hg) < ⊤) : Mem hg p U where
  borel _ hχ J := (hU.entries hχ J).continuousOn.aestronglyMeasurable
    (OpenPartialHomeomorph.open_target _).measurableSet
  finite := hf

theorem half_exponent : ENNReal.ofReal (1 - (1 / 2 : ℝ)) / 2 + ENNReal.ofReal (1 / 2 : ℝ) / 6 =
    (3 : ℝ≥0∞)⁻¹ := by
  have h₂ : ENNReal.ofReal (1 - (1 / 2 : ℝ)) / 2 = ENNReal.ofReal (1 / 4) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have h₆ : ENNReal.ofReal (1 / 2 : ℝ) / 6 = ENNReal.ofReal (1 / 12) := by
    rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by simp, ← ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [h₂, h₆, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

omit [ChartedSpace X N] [IsManifold 𝓘(ℝ, X) ∞ N] [SecondCountableTopology N] [T2Space N] in
/-- Interpolation of `L³` between `L²` and `L⁶` for a continuous function. -/
theorem interpolate_three {V : Type*} [NormedAddCommGroup V] {f : N → V} (hf : Continuous f)
    (μ : Measure N) :
    eLpNorm f 3 μ ≤ eLpNorm f 2 μ ^ (1 / 2 : ℝ) * eLpNorm f 6 μ ^ (1 / 2 : ℝ) := by
  have h := Sequence.interpolation (μ := μ) (f := f) hf.norm.measurable
    (θ := 1 / 2) (by constructor <;> norm_num) half_exponent
  rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h

theorem product_bound {a d r u c η : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hu : 0 ≤ u) (hc : 0 ≤ c)
    (h₆ : u ≤ c * d) (h₃ : r ≤ a ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ)) (h : a + d ≤ η) (h₁ : η ≤ 1) :
    r ≤ c ^ (1 / 2 : ℝ) * η ∧ a + d + r * u ≤ (1 + c ^ (3 / 2 : ℝ)) * η := by
  have hη : 0 ≤ η := (add_nonneg ha hd).trans h
  have hu' : u ≤ c * η := h₆.trans (mul_le_mul_of_nonneg_left (by linarith) hc)
  have hr : r ≤ c ^ (1 / 2 : ℝ) * η := by
    refine h₃.trans ((mul_le_mul (Real.rpow_le_rpow ha (by linarith : a ≤ η) (by norm_num))
      (Real.rpow_le_rpow hu hu' (by norm_num)) (Real.rpow_nonneg hu _)
        (Real.rpow_nonneg hη _)).trans_eq ?_)
    rw [Real.mul_rpow hc hη, mul_left_comm, ← Real.rpow_add_of_nonneg hη (by norm_num)
      (by norm_num), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  refine ⟨hr, ?_⟩
  have hc' : c ^ (1 / 2 : ℝ) * c = c ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add_one' hc (by norm_num)]
    norm_num
  have hp : r * u ≤ c ^ (3 / 2 : ℝ) * η := calc
    r * u ≤ (c ^ (1 / 2 : ℝ) * η) * (c * η) :=
      mul_le_mul hr hu' hu (mul_nonneg (Real.rpow_nonneg hc _) hη)
    _ = c ^ (3 / 2 : ℝ) * (η * η) := by rw [← hc']; ring
    _ ≤ c ^ (3 / 2 : ℝ) * (η * 1) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₁ hη) (Real.rpow_nonneg hc _)
    _ = c ^ (3 / 2 : ℝ) * η := by rw [mul_one]
  linarith

/-- The Sobolev inequality for the array `A` on a complete leaf with (S). -/
theorem array_sobolev {K : ℝ} (hs : IsSlice (C.spatial L)) (hS : IsSobolev (C.spatial L) K)
    (h₂ : MemLp (spatialArray C j) 2 (volumeMeasure (C.spatial L)))
    (hd : Mem (C.spatial L) 2 (differential (spatialArray C j))) :
    MemLp (spatialArray C j) 6 (volumeMeasure (C.spatial L)) ∧
      MemLp (spatialArray C j) 3 (volumeMeasure (C.spatial L)) ∧
      lpNorm (spatialArray C j) 6 (volumeMeasure (C.spatial L)) ≤
        K * size (C.spatial L) 2 (differential (spatialArray C j)) ∧
      lpNorm (spatialArray C j) 3 (volumeMeasure (C.spatial L)) ≤
        lpNorm (spatialArray C j) 2 (volumeMeasure (C.spatial L)) ^ (1 / 2 : ℝ) *
          lpNorm (spatialArray C j) 6 (volumeMeasure (C.spatial L)) ^ (1 / 2 : ℝ) := by
  have hA := spatialArray_smooth C L
  have hm := h₂.aestronglyMeasurable
  have h₆ := sobolev_function hS hs (Or.inl rfl) hA h₂.2 hd.finite
  have h₆' : MemLp (spatialArray C j) 6 (volumeMeasure (C.spatial L)) :=
    ⟨hm, h₆.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hd.finite)⟩
  have h₃ := interpolate_three hA.continuous (volumeMeasure (C.spatial L))
  have ht : eLpNorm (spatialArray C j) 2 (volumeMeasure (C.spatial L)) ^ (1 / 2 : ℝ) *
      eLpNorm (spatialArray C j) 6 (volumeMeasure (C.spatial L)) ^ (1 / 2 : ℝ) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h₂.2.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h₆'.2.ne)
  refine ⟨h₆', ⟨hm, h₃.trans_lt ht⟩, ?_, ?_⟩
  · have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd.finite.ne) h₆
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hS.1, toReal_eLpNorm hm] at h
  · have h := ENNReal.toReal_mono ht.ne h₃
    rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, toReal_eLpNorm hm,
      toReal_eLpNorm hm, toReal_eLpNorm hm] at h

omit [T2Space N] in
/-- The external one-form is bounded by the array in every `L^p`. -/
theorem external_mem {p : ℝ≥0∞} (h : MemLp (spatialArray C j) p (volumeMeasure (C.spatial L))) :
    Mem (C.spatial L) p (external C j) ∧ size (C.spatial L) p (external C j) ≤
      lpNorm (spatialArray C j) p (volumeMeasure (C.spatial L)) := by
  have hb : eLpNorm (length (C.spatial L) (external C j)) p (volumeMeasure (C.spatial L)) ≤
      eLpNorm (spatialArray C j) p (volumeMeasure (C.spatial L)) :=
    eLpNorm_mono fun x => by
      rw [Real.norm_of_nonneg (length_nonneg _ _ x)]
      exact external_length C L x
  refine ⟨mem_of_smooth (external_smooth C L) (hb.trans_lt h.2), ?_⟩
  rw [← toReal_eLpNorm h.aestronglyMeasurable]
  exact ENNReal.toReal_mono h.2.ne hb

omit [T2Space N] in
/-- The covariant derivative of the external one-form in `L²`. -/
theorem external_derivative_mem
    (h₃ : MemLp (spatialArray C j) 3 (volumeMeasure (C.spatial L)))
    (h₆ : MemLp (spatialArray C j) 6 (volumeMeasure (C.spatial L)))
    (hd : Mem (C.spatial L) 2 (differential (spatialArray C j))) :
    Mem (C.spatial L) 2 (cov (C.spatial L).toSmoothMetric (external C j)) ∧
      size (C.spatial L) 2 (cov (C.spatial L).toSmoothMetric (external C j)) ≤
        size (C.spatial L) 2 (differential (spatialArray C j)) +
          lpNorm (spatialArray C j) 3 (volumeMeasure (C.spatial L)) *
            lpNorm (spatialArray C j) 6 (volumeMeasure (C.spatial L)) := by
  have hm := h₃.aestronglyMeasurable
  have hb : eLpNorm (length (C.spatial L) (cov (C.spatial L).toSmoothMetric (external C j))) 2
      (volumeMeasure (C.spatial L)) ≤
        eLpNorm (length (C.spatial L) (differential (spatialArray C j))) 2
          (volumeMeasure (C.spatial L)) +
            eLpNorm (spatialArray C j) 3 (volumeMeasure (C.spatial L)) *
              eLpNorm (spatialArray C j) 6 (volumeMeasure (C.spatial L)) := by
    refine (eLpNorm_mono_real fun x => ?_).trans ((eLpNorm_add_le hd.memLp.1 (hm.norm.mul hm.norm)
      (by norm_num)).trans (add_le_add_right ((holder_three_six hm.norm hm.norm).trans_eq ?_) _))
    · rw [Real.norm_of_nonneg (length_nonneg _ _ x)]
      exact external_derivative_length C L x
    · rw [eLpNorm_norm, eLpNorm_norm]
  have ht := ENNReal.add_lt_top.mpr ⟨hd.finite, ENNReal.mul_lt_top h₃.2 h₆.2⟩
  refine ⟨mem_of_smooth ((external_smooth C L).derivative _) (hb.trans_lt ht), ?_⟩
  have h := ENNReal.toReal_mono ht.ne hb
  rwa [ENNReal.toReal_add hd.finite.ne (ENNReal.mul_ne_top h₃.2.ne h₆.2.ne), ENNReal.toReal_mul,
    toReal_eLpNorm hm, toReal_eLpNorm hm] at h

/-- **Lemma `st:coulomb-restart:intrinsic`.** On a complete leaf with (S) let `A` be the spatial
array and `Γ(X) = (A_X)_rot` the external one-form. If `‖A‖₂ + ‖dA‖₂ ≤ η ≤ 1`, then
`‖A‖₆ ≤ C_S ‖dA‖₂` and `Γ` belongs to the external space `H¹` with
`‖Γ‖_{H¹} ≤ ‖A‖₂ + ‖dA‖₂ + ‖A‖₃‖A‖₆ ≤ (1 + C_S^{3/2}) η`. The last clause is the `L³` bound. -/
theorem intrinsic {K η : ℝ} (hs : IsSlice (C.spatial L)) (hS : IsSobolev (C.spatial L) K)
    (h₂ : MemLp (spatialArray C j) 2 (volumeMeasure (C.spatial L)))
    (hd : Mem (C.spatial L) 2 (differential (spatialArray C j)))
    (h : lpNorm (spatialArray C j) 2 (volumeMeasure (C.spatial L)) +
      size (C.spatial L) 2 (differential (spatialArray C j)) ≤ η) (h₁ : η ≤ 1) :
    (MemLp (spatialArray C j) 6 (volumeMeasure (C.spatial L)) ∧
      lpNorm (spatialArray C j) 6 (volumeMeasure (C.spatial L)) ≤
        K * size (C.spatial L) 2 (differential (spatialArray C j))) ∧
    IsH1 (C.spatial L) (external C j) (cov (C.spatial L).toSmoothMetric (external C j)) ∧
    normH1 (C.spatial L) (external C j) (cov (C.spatial L).toSmoothMetric (external C j)) ≤
      lpNorm (spatialArray C j) 2 (volumeMeasure (C.spatial L)) +
        size (C.spatial L) 2 (differential (spatialArray C j)) +
          lpNorm (spatialArray C j) 3 (volumeMeasure (C.spatial L)) *
            lpNorm (spatialArray C j) 6 (volumeMeasure (C.spatial L)) ∧
    lpNorm (spatialArray C j) 2 (volumeMeasure (C.spatial L)) +
        size (C.spatial L) 2 (differential (spatialArray C j)) +
          lpNorm (spatialArray C j) 3 (volumeMeasure (C.spatial L)) *
            lpNorm (spatialArray C j) 6 (volumeMeasure (C.spatial L)) ≤
      (1 + K ^ (3 / 2 : ℝ)) * η ∧
    Mem (C.spatial L) 3 (external C j) ∧
      size (C.spatial L) 3 (external C j) ≤ K ^ (1 / 2 : ℝ) * η := by
  obtain ⟨h₆, h₃, hK, hi⟩ := array_sobolev C L hs hS h₂ hd
  have hv := external_mem C L h₂
  have hD := external_derivative_mem C L h₃ h₆ hd
  have h₃' := external_mem C L h₃
  have hb := product_bound lpNorm_nonneg ENNReal.toReal_nonneg lpNorm_nonneg hS.1 hK hi h h₁
  refine ⟨⟨h₆, hK⟩, ⟨hv.1, hD.1, (external_smooth C L).weak _⟩, ?_, hb.2, h₃'.1,
    h₃'.2.trans hb.1⟩
  exact (add_le_add hv.2 hD.2).trans_eq (add_assoc _ _ _).symm

end Curvature.Coulomb.Restart
