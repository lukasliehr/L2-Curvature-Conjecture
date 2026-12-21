import Curvature.Weighted.Elliptic.FilledInverse.Coefficients
import Curvature.Weighted.Elliptic.FilledInverse.Scalar

/-!
# The three weighted products on a smaller exterior

For Lemma 16.24 (`st:weighted-elliptic-b:filled-inverse`) apply
the scalar identity on ambient weak derivatives. Restriction to
the original end does not change it almost everywhere. Each
term is estimated with the same ordered norm.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic
open Harmonic (metricMatrix)
open RicciCoordinates (Mat)

namespace Ordered

variable {z : X → ℝ} {Ω : Region} {G : X → Mat 3} {v : X → ℝ}
    (hz : MemWeighted ⊤ 2 (-1/2) z)
include hz

theorem error_estimate
    (ha : AEStronglyMeasurable (fun x => ‖1-(G x)⁻¹‖) (vol Ω))
    (hb : AEStronglyMeasurable (drift G) (vol Ω))
    (hv : AEStronglyMeasurable (fun x => weight x * v x) (vol Ω)) :
    eLpNorm (fun x => weight x * (Geometric.operator ⊤ G v z x + Euclidean.laplace z x)) 2 (vol Ω) ≤
      eLpNorm (fun x => ‖1-(G x)⁻¹‖) ⊤ (vol Ω) * ellipticNorm 2 (-1/2) z +
      eLpNorm (drift G) 3 (vol Ω) * (sixCost * ellipticNorm 2 (-1/2) z) +
      eLpNorm (fun x => weight x * v x) 2 (vol Ω) * eLpNorm z ⊤ (vol Ω) := by
  let a := fun x => ‖1-(G x)⁻¹‖
  let b := fun x => ‖drift G x‖
  let c := fun x => ‖weight x * v x‖
  let u := fun x => ‖z x‖
  have hm : AEStronglyMeasurable z volume := by
    rw [← vol_top]; exact hz.1.localL2.aestronglyMeasurable
  have h₁ : AEStronglyMeasurable (a * second z) (vol Ω) :=
    ha.mul (second_measurable hz).restrict
  have h₂ : AEStronglyMeasurable (b * first z) (vol Ω) :=
    hb.norm.mul (first_measurable hz).restrict
  have h₃ : AEStronglyMeasurable (c * u) (vol Ω) := hv.norm.mul hm.norm.restrict
  have he : eLpNorm (a * second z) 2 (vol Ω) ≤ eLpNorm a ⊤ (vol Ω) * ellipticNorm 2 (-1/2) z := by
    have hh := eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2
      ((second_measurable hz).restrict (s := (Ω : Set X))) a
    exact hh.trans (mul_le_mul_right ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      second_bound) _)
  have hg := pair hz (Ω := Ω) hb.norm
  rw [eLpNorm_norm] at hg
  have hf : eLpNorm (c * u) 2 (vol Ω) ≤
      eLpNorm (fun x => weight x * v x) 2 (vol Ω) * eLpNorm z ⊤ (vol Ω) := by
    have hh := eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top 2 u hv.norm
    rw [eLpNorm_norm,show eLpNorm u ⊤ (vol Ω) = _ from eLpNorm_norm z] at hh
    exact hh
  have ht := eLpNorm_add_le (h₁.add h₂) h₃ (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hs := eLpNorm_add_le h₁ h₂ (by norm_num : (1:ℝ≥0∞) ≤ 2)
  refine le_trans (eLpNorm_mono_real (g := a * second z + b * first z + c * u)
    (fun x => error_bound G v z x)) ?_
  refine ht.trans (add_le_add (hs.trans (add_le_add he ?_)) hf)
  exact hg.trans (mul_le_mul_right
    (mul_le_mul_right (ordered_weight_comparison hz.1 (-1/2)).1 _) _)

theorem outer_value {R : ℝ} (hR : 0 < R) :
    eLpNorm z ⊤ (vol (exterior (2*R))) ≤ ENNReal.ofReal (R^(-1/2:ℝ)) *
      (pointConstant (-1/2) * ellipticNorm 2 (-1/2) z) := by
  rw [eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_enorm_bound ?_
  filter_upwards [ae_restrict_of_ae hz.pointwise_ae,
    ae_restrict_mem (exterior (2*R)).isOpen.measurableSet] with x hx h'
  rw [show -(-1/2:ℝ) = 1/2 by norm_num] at hx
  exact (strip_enorm hR h' z).trans (mul_le_mul_right (hx.trans
    (mul_le_mul_right (ordered_weight_comparison hz.1 (-1/2)).1 _)) _)

end Ordered

namespace AtlasData
local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    (A : AtlasData hg) (i : Fin A.ne) {R : ℝ}

theorem outer_inverse (hR : A.R₀ ≤ R) :
    eLpNorm (fun x => ‖1-(metricMatrix (A.ends i) g x)⁻¹‖) ⊤ (vol (exterior (2*R))) ≤
      matrixCost A.Λ * ENNReal.ofReal (R^(-1/2:ℝ)) * A.Qg := by
  rw [eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_enorm_bound ?_
  filter_upwards [ae_restrict_mem (exterior (2*R)).isOpen.measurableSet] with x hx
  rw [enorm_norm]
  exact A.outer_excess i hR hx

variable [MeasurableSpace M] [BorelSpace M]

theorem products {V : M → ℝ} (hV : MemLp (fun p => A.w p * V p) 2 A.μ)
    (hR : A.R₀ ≤ R) {z : X → ℝ} (hz : MemWeighted ⊤ 2 (-1/2) z) :
    let T := ellipticNorm 2 (-1/2) z
    let d := ENNReal.ofReal (R^(-1/2:ℝ))
    eLpNorm (fun x => weight x * (A.endJ i V z x + Euclidean.laplace z x))
      2 (vol (exterior (2*R))) ≤
      matrixCost A.Λ * d * A.Qg * T +
      driftCost A.Λ * d * A.Qg * (Ordered.sixCost * T) +
      ENNReal.ofReal (A.Λ ^ (3/4:ℝ)) * eLpNorm (fun p => A.w p * V p) 2 A.μ *
        (d * (pointConstant (-1/2) * T)) := by
  have ht := A.outer_target i hR
  have hs : (exterior (2*R) : Set X) ⊆ exterior A.R₀ :=
    fun x hx => (A.end_mem i).mp (ht hx)
  let G := metricMatrix (A.ends i) g
  let v := V ∘ (A.ends i).symm
  have he : (fun x => weight x * (A.endJ i V z x + Euclidean.laplace z x)) =ᵐ[vol (exterior (2*R))]
      fun x => weight x * (Geometric.operator ⊤ G v z x + Euclidean.laplace z x) := by
    filter_upwards [(A.endJ_eq i V hz.1).filter_mono (ae_mono (Measure.restrict_mono_set _ hs))]
      with x hx
    rw [hx]
  have ha : ContinuousOn (fun x => ‖1-(G x)⁻¹‖) (exterior (2*R)) :=
    (continuousOn_const.sub ((A.inverse_continuous (.inl i)).mono ht)).norm
  have hb : ContinuousOn (drift G) (exterior (2*R)) := (A.drift_continuous (.inl i)).mono ht
  have hm := (exterior (2*R)).isOpen.measurableSet
  obtain ⟨hu,hv⟩ := A.weighted_V i V hV hR
  rw [eLpNorm_congr_ae he]
  refine (Ordered.error_estimate hz (G := G) (v := v) (ha.aestronglyMeasurable hm)
    (hb.aestronglyMeasurable hm) hu).trans ?_
  exact add_le_add (add_le_add (mul_le_mul_left (A.outer_inverse i hR) _)
      (mul_le_mul_left (A.outer_drift i hR) _))
    (mul_le_mul' hv (Ordered.outer_value hz (A.radius_pos.trans_le hR)))

end AtlasData
end Curvature.Weighted.Elliptic
