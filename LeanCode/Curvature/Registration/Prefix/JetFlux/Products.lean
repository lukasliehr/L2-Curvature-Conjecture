import Curvature.Registration.Prefix.JetFlux.ConnectionSection
import Curvature.Registration.Prefix.JetFlux.Pointwise

/-!
# Unweighted face products and the scalar derivative term

For `jet:flux`, the section estimate is on the given face with no
lapse in its measure. The scalar derivative estimate is transferred
from the lapsed norm on that same face.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Prefix.JetFlux
open ScalarRegion (projection)

open Family
open Regional.Contraction (fullFace)
open Extension.Classical (Choices Setup)
open Angular (Sphere)
open Harmonic (X)
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Family.Base W F A)

variable (C : I.Configuration) (i : Fin 2) (θ : Sphere) (v : ℝ)

def ν :=
  (unweightedMeasure (I.cap.B.phases i) θ v).restrict (Subtype.val ⁻¹' I.D)

theorem transfer (f : I.cap.R.M → ℝ) :
    eLpNorm (fun x => f x.val) 2 (ν I i θ v) =
      eLpNorm (f ∘ I.cap.R.Y) 2 ((C.faces i θ v).measure.restrict C.setting.region.Ω) := by
  let P := I.cap.B.phases i
  have he : MeasurableEmbedding (Subtype.val : P.face θ v → I.cap.R.M) :=
    MeasurableEmbedding.subtype_coe (measurableSet_eq_fun
      (Coarea.scalar_contMDiff (P.setting θ).smooth_u).continuous.measurable measurable_const)
  have hs : ∀ᵐ z ∂(C.faces i θ v).measure.restrict C.setting.region.Ω, z ∈ SpatialCap.slab :=
    (ae_restrict_mem C.setting.region.compact.measurableSet).mono fun _ hz =>
      (I.G.capParameters I.size).subset hz.1.1
  change eLpNorm (f ∘ Subtype.val) 2 _ = _
  rw [← he.eLpNorm_map_measure,ν,← I.unweighted_face_measure C i θ v,I.cap.R.Y_eLpNorm hs]

theorem product {f g : I.cap.R.M → ℝ} {a b : ℝ≥0∞}
    (hf : Continuous f) (hg : Continuous g)
    (ha : OnSections C.setting.region (C.faces i θ v) (f ∘ I.cap.R.Y) a)
    (hb : OnSections C.setting.region (C.faces i θ v) (g ∘ I.cap.R.Y) b) :
    eLpNorm (fun x => f x.val * g x.val) 2 (ν I i θ v) ≤ a * b := by
  have hy : ContinuousOn I.cap.R.Y C.setting.region.Ω :=
    I.cap.R.Y_continuous.mono fun _ hz => (I.G.capParameters I.size).subset hz.1.1
  rw [transfer I C i θ v (fun p => f p * g p)]
  exact section_product C.setting.region (C.faces i θ v) (hf.comp_continuousOn hy)
    (hg.comp_continuousOn hy) ha hb

def lapseFactor : ℝ≥0∞ := (2:ℝ≥0∞) ^ (1/2:ℝ)

theorem derivative_size (q : ℕ) :
    eLpNorm (fun x => faceDerivative (I.cap.B.phases i) θ q x.val) 2 (ν I i θ v) ≤
      lapseFactor * I.Y (q+1) := by
  let P := I.cap.B.phases i
  let μ := (P.μL θ v).restrict (Subtype.val ⁻¹' I.D)
  have he : (1/2:ℝ≥0∞) • ν I i θ v ≤ μ := by
    have hu := Measure.restrict_mono_measure
      (unweighted_le P θ v I.cap.B.bounds.lapse) (Subtype.val ⁻¹' I.D)
    rw [Measure.restrict_smul] at hu
    exact hu
  have hm : ν I i θ v ≤ (2:ℝ≥0∞) • μ := by
    calc
      _ = (2:ℝ≥0∞) • ((1/2:ℝ≥0∞) • ν I i θ v) := by
        rw [smul_smul,one_div,ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,one_smul]
      _ ≤ _ := by
        intro U
        rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
        exact mul_le_mul_right (he U) _
  have hf : fullFace P I.D (I.cap.R.w q) θ v ≤ I.Y (q+1) :=
    (le_iSup_of_le i (le_iSup_of_le θ (le_iSup_of_le v le_rfl)) :
      fullFace P I.D (I.cap.R.w q) θ v ≤ I.faceSize (I.cap.R.w q)).trans (I.face_le_Y q)
  refine (eLpNorm_le_of_measure_le_smul hm).trans ?_
  rw [smul_eq_mul,ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat]
  exact mul_le_mul_right hf _

theorem size_continuous (R : UnitSlab true) (q : ℕ) : Continuous (R.sizeAt q) :=
  (continuous_finsetSum _ fun J _ => ((R.w_smooth q J).mdifferentiable.continuous.pow 2)).sqrt

theorem product_continuous (R : UnitSlab true) (q : ℕ) : Continuous (products R q) :=
  continuous_finsetSum _ fun _ _ => (size_continuous R _).mul (size_continuous R _)

theorem connection_continuous (R : UnitSlab true) (q : ℕ) : Continuous (connectionTerm R q) :=
  R.full_smooth.cont.mul (size_continuous R q)

end Curvature.Registration.Prefix.JetFlux
