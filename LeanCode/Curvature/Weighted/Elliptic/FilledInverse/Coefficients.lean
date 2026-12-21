import Curvature.Weighted.Elliptic.Forward.End.Bounds
import Curvature.Weighted.Elliptic.Measure
import Curvature.Green.Comparison.Norm

/-!
# Small coefficients on an arbitrary far end

For Lemma 16.24 (`st:weighted-elliptic-b:filled-inverse`), remove
the weight on the smaller exterior. The inverse error is measured
in the Frobenius norm and the contracted Christoffel symbols use
the Euclidean norm over their remaining index.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic
open Harmonic (metricMatrix)
open Harmonic.Buffered (symbols)
open RicciCoordinates (Γ Mat)

namespace Ordered

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ} {x : X}

theorem strip_weight (hR : 0 < R) (hx : x ∈ exterior (2*R)) (f : X → E) :
    ‖f x‖ ≤ R^(-1/2:ℝ) * ‖powWeight (1/2) f x‖ := by
  have he : R ≤ weight x := (show R < 2*R by linarith).le.trans
    ((le_of_lt (show 2*R < ‖x‖ from hx)).trans (norm_le_weight x))
  rw [powWeight_norm,neg_div,Real.rpow_neg hR.le,le_inv_mul_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hR.le he (by norm_num)) (norm_nonneg _)

theorem strip_enorm (hR : 0 < R) (hx : x ∈ exterior (2*R)) (f : X → E) :
    ‖f x‖ₑ ≤ ENNReal.ofReal (R^(-1/2:ℝ)) * ‖powWeight (1/2) f x‖ₑ := by
  rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (strip_weight hR hx f)

end Ordered

namespace AtlasData
local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    (A : AtlasData hg) (i : Fin A.ne) {R : ℝ}

def matrixCost (Λ : ℝ) := ENNReal.ofReal Λ * (connectionCost * ENNReal.ofReal Λ)
def driftCost (Λ : ℝ) := ENNReal.ofReal (√3 * Λ) * (connectionCost * ENNReal.ofReal Λ)

theorem outer_mono (hR : A.R₀ ≤ R) :
    (exterior (2*R) : Set X) ⊆ exterior (2*A.R₀) :=
  fun _ hx => lt_of_le_of_lt (by linarith : 2*A.R₀ ≤ 2*R) hx

theorem outer_target (hR : A.R₀ ≤ R) :
    (exterior (2*R) : Set X) ⊆ (A.ends i).target :=
  fun _ hx => (A.end_mem i).mpr ((by linarith [A.radius] : A.R₀ < 2*R).trans hx)

theorem outer_weight (hR : A.R₀ ≤ R) {x : X} (hx : x ∈ exterior (2*R)) :
    A.w ((A.ends i).symm x) = weight x :=
  A.w_end i x (le_of_lt (show 2*A.R₀ < ‖x‖ from A.outer_mono hR hx))

theorem outer_excess (hR : A.R₀ ≤ R) {x : X} (hx : x ∈ exterior (2*R)) :
    ‖1 - (metricMatrix (A.ends i) g x)⁻¹‖ₑ ≤
      matrixCost A.Λ * ENNReal.ofReal (R^(-1/2:ℝ)) * A.Qg := by
  have hh : ‖powWeight (1/2) (A.excess i) x‖ₑ ≤ connectionCost * ENNReal.ofReal A.Λ * A.Qg :=
    (le_iSup₂_of_le x (A.outer_mono hR hx) le_rfl).trans (le_self_add.trans (A.weighted_connection i))
  have he := (Ordered.strip_enorm (A.radius_pos.trans_le hR) hx (A.excess i)).trans
    (mul_le_mul_right hh _)
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (A.inv_error (.inl i) (A.outer_target i hR hx))).trans ?_
  rw [ENNReal.ofReal_mul (zero_le_one.trans A.one),ofReal_norm]
  exact (mul_le_mul_right he _).trans_eq (by unfold matrixCost; ac_rfl)

theorem outer_symbols (hR : A.R₀ ≤ R) :
    eLpNorm (symbols (metricMatrix (A.ends i) g)) 3 (vol (exterior (2*R))) ≤
      ENNReal.ofReal (R^(-1/2:ℝ)) * (connectionCost * ENNReal.ofReal A.Λ * A.Qg) := by
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (c := R^(-1/2:ℝ)) (g := powWeight (1/2) (symbols (metricMatrix (A.ends i) g))) ?_ 3).trans ?_
  · filter_upwards [ae_restrict_mem (exterior (2*R)).isOpen.measurableSet] with x hx using
      Ordered.strip_weight (A.radius_pos.trans_le hR) hx _
  · exact mul_le_mul_right ((eLpNorm_mono_measure _ (Measure.restrict_mono_set _
      (A.outer_mono hR))).trans (le_add_self.trans (A.weighted_connection i))) _

theorem outer_drift (hR : A.R₀ ≤ R) :
    eLpNorm (drift (metricMatrix (A.ends i) g)) 3 (vol (exterior (2*R))) ≤
      driftCost A.Λ * ENNReal.ofReal (R^(-1/2:ℝ)) * A.Qg := by
  have hh : ∀ᵐ x ∂vol (exterior (2*R)),
      ‖drift (metricMatrix (A.ends i) g) x‖ ≤
        √3 * A.Λ * ‖symbols (metricMatrix (A.ends i) g) x‖ := by
    filter_upwards [ae_restrict_mem (exterior (2*R)).isOpen.measurableSet] with x hx
    exact (drift_bound _ x).trans (mul_le_mul_of_nonneg_right
      (A.inverse_norm (.inl i) (A.outer_target i hR hx)) (norm_nonneg _))
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hh 3).trans
    ((mul_le_mul_right (A.outer_symbols i hR) _).trans_eq ?_)
  unfold driftCost
  ac_rfl

theorem inverse_continuous (q : A.Index) :
    ContinuousOn (fun x => (metricMatrix (A.chart q) g x)⁻¹) (A.chart q).target :=
  (MatrixBounds.smooth_inverse (Harmonic.smooth_metricMatrix hg (A.atlas q)) fun x hx =>
    ((Harmonic.coordinate_metric hg (A.atlas q)).pos x hx).det_pos.ne').continuousOn

theorem drift_continuous (q : A.Index) :
    ContinuousOn (drift (metricMatrix (A.chart q) g)) (A.chart q).target := by
  apply Continuous.comp_continuousOn (PiLp.continuous_toLp 2 _)
  apply continuousOn_pi.mpr
  intro k
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  exact ((RicciCoordinates.coord i j).continuous.comp_continuousOn
    (A.inverse_continuous q)).mul (A.gamma_smooth q k i j).continuousOn

variable [MeasurableSpace M] [BorelSpace M]

theorem weighted_V (V : M → ℝ) (hV : MemLp (fun p => A.w p * V p) 2 A.μ)
    (hR : A.R₀ ≤ R) :
    let U := fun x => weight x * V ((A.ends i).symm x)
    AEStronglyMeasurable U (vol (exterior (2*R))) ∧
    eLpNorm U 2 (vol (exterior (2*R))) ≤
      ENNReal.ofReal (A.Λ ^ (3/4:ℝ)) * eLpNorm (fun p => A.w p * V p) 2 A.μ := by
  let f := fun p => A.w p * V p
  have hc := (A.comparison (.inl i)).scalar hg (A.end_atlas i)
    (A.ends i).open_source.measurableSet.nullMeasurableSet f 2
  have he : (fun x => weight x * V ((A.ends i).symm x)) =ᵐ[vol (exterior (2*R))]
      f ∘ (A.ends i).symm := by
    filter_upwards [ae_restrict_mem (exterior (2*R)).isOpen.measurableSet] with x hx
    simp only [Function.comp_apply,f,A.outer_weight i hR hx]
  have hs := Measure.restrict_mono_set (volume : Measure X) (A.outer_target i hR)
  refine ⟨((chart_measurable hg (A.end_atlas i) hV.1).mono_measure hs).congr he.symm,?_⟩
  have hb : eLpNorm (f ∘ (A.ends i).symm) 2 (volume.restrict (A.ends i).target) ≤
      ENNReal.ofReal (A.Λ ^ (3/4:ℝ)) * eLpNorm f 2 (A.μ.restrict (A.ends i).source) := by
    have H := hc.2
    change eLpNorm (f ∘ (A.ends i).symm) 2
      (volume.restrict ((A.ends i) '' (A.ends i).source)) ≤ _ at H
    rw [(A.ends i).image_source_eq_target] at H
    norm_num at H
    exact H
  rw [eLpNorm_congr_ae he]
  exact (eLpNorm_mono_measure _ hs).trans
    (hb.trans (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _))

end AtlasData
end Curvature.Weighted.Elliptic
