import Curvature.Optical.Bootstrap.Sharp
import Curvature.Optical.Buffer.Angular.Ordinary
import Curvature.Optical.MassiveShear.Prefix.CapHalf
import Curvature.Optical.MassiveShear.Prefix.Ordinary
import Curvature.Optical.MassiveShear.Prefix.SharpRow
import Curvature.Optical.MassiveShear.Prefix.Turn

/-!
# The hypotheses 1 to 5 on the faces of the angular prefix

For Theorem `st:fd115-2:massive`. One constant dominates all quantitative rows. It depends only on
the constants of the preparation and on the constant of the sharp estimate, and is fixed before the
slab, the sizes and the prefix.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear.Prefix

open AngularGeometry AngularGeometry.NormalSlab
open Angular (Sphere Space planeAt)
open Bootstrap (threshold massiveCost faceCost)
open Bootstrap.SharpEstimate (Conclusion)
open Buffer (AngularChoices AngularPrefix transferConst one_le_transferConst)
open Massive (atTime)
open NormalData (minus)
open Sharp (X)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p₀ : Initial.Annulus.Parameters A} {P : AngularChoices p₀} {S h η : ℝ}

/-- The constant of the ordinary estimate `st:fd115-1:ordinary`. -/
def ordinaryConst (K Λ : ℝ) : ℝ := AngularPrefix.ordinary_derivatives.choose K Λ

theorem ordinaryConst_nonneg (K Λ : ℝ) : 0 ≤ ordinaryConst K Λ :=
  AngularPrefix.ordinary_derivatives.choose_spec.1 K Λ

theorem ordinarySum_le (D : AngularPrefix P S h η) (f : Buffer.Face) :
    f.ordinarySum D.buffer.toBufferSlab ≤
      ENNReal.ofReal (ordinaryConst P.Kb P.par.Λ * η) :=
  (AngularPrefix.ordinary_derivatives.choose_spec.2 D f).1

/-- The constant of item 2. -/
def ordinaryRow (P : AngularChoices p₀) : ℝ :=
  (10 + 2*√P.Ks) * ordinaryConst P.Kb P.par.Λ + faceCost P.Ks + P.Ks

/-- The comparison constant `K_f`, for the constant B of the sharp estimate. -/
def faceConst (P : AngularChoices p₀) (B : ℝ) : ℝ :=
  2 + massiveCost P.Ks + ordinaryRow P + 2*P.Ks + 4*massiveCost P.Ks +
    2*√P.Ks*transferConst P.Kb P.par.Λ + B

theorem faceConst_ge (P : AngularChoices p₀) {B : ℝ} (hB : 0 ≤ B) :
    2 ≤ faceConst P B ∧ massiveCost P.Ks ≤ faceConst P B ∧ ordinaryRow P ≤ faceConst P B ∧
      2*P.Ks ≤ faceConst P B ∧ 4*massiveCost P.Ks ≤ faceConst P B ∧
        2*√P.Ks*transferConst P.Kb P.par.Λ ≤ faceConst P B ∧ B ≤ faceConst P B := by
  obtain ⟨-,-,-,h₁,h₂⟩ := Bootstrap.constants P.one_le_Ks
  have h₃ := P.one_le_Ks
  have h₄ := ordinaryConst_nonneg P.Kb P.par.Λ
  have h₅ := one_le_transferConst P.Kb P.par.Λ
  have h₆ : 0 ≤ (10 + 2*√P.Ks) * ordinaryConst P.Kb P.par.Λ := by positivity
  have h₇ : 0 ≤ 2*√P.Ks*transferConst P.Kb P.par.Λ := by positivity
  have h₈ : 0 ≤ ordinaryRow P := by
    unfold ordinaryRow
    linarith
  unfold faceConst
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

private theorem collect_ordinary {x y z s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 0 ≤ s) : 7*ENNReal.ofReal x + ENNReal.ofReal x + ENNReal.ofReal x +
      ENNReal.ofReal s * ENNReal.ofReal x + ENNReal.ofReal y + ENNReal.ofReal z +
        ENNReal.ofReal x = ENNReal.ofReal ((10+s)*x + y + z) := by
  have h₇ : (7:ℝ≥0∞) = ENNReal.ofReal 7 := by simp
  rw [h₇,← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul hs,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

variable (D : AngularPrefix P S h η) {hs ηs B : ℝ}
    (Hs : Conclusion P.cutoff P.profiles P.Ks hs ηs B) (hh : h ≤ hs) (hη : η ≤ ηs)

include D Hs hh hη in
/-- The size tests of the sharp estimate include the threshold of the planes. -/
theorem small_of_sharp : h + η ≤ threshold P.Ks :=
  (Hs.positive D.sharp hh hη D.time.1 D.size.1 minus pole 0).choose

variable (hl : h + η ≤ threshold P.Ks) (v : ℝ) (θ : Sphere)

include Hs hh hη in
theorem six_le : Bootstrap.Degenerate.six (selected D hl v θ).toSelection
    (selected D hl v θ).comparison ≤ ENNReal.ofReal (B*η) := by
  obtain ⟨_,_,_,_,_,H,-⟩ := Hs.positive D.sharp hh hη D.time.1 D.size.1 minus θ (-v)
  exact H.six

theorem prefix_density (y : X) : P.Ks⁻¹ ≤ (prefixFace D hl v θ).setting.J (0,y) := by
  have hz : ((0:ℝ),y) ∈ ClosedData.cylinder 0 S X :=
    ⟨(selected D hl v θ).setting.initial,mem_univ _⟩
  exact ((selected D hl v θ).density hz).1.trans_eq ((carries D hl v θ).face_J hz).symm

theorem prefix_slices {K : ℝ} (hK : massiveCost P.Ks ≤ K) (t : Heat.Parameter.Time S) :
    (atTime (prefixFace D hl v θ).setting t).Bounds K h η := by
  have h₁ := ((selected D hl v θ).slices t).enlarge hK
  rwa [← (carries D hl v θ).face_plane t] at h₁

theorem prefix_ordinary :
    (prefixFace D hl v θ).ordinary ≤ ENNReal.ofReal (ordinaryRow P * η) := by
  have hη₀ : 0 ≤ η := D.size.1.le
  have h₀ := ordinaryConst_nonneg P.Kb P.par.Λ
  have hk := (Bootstrap.constants P.one_le_Ks).2.2.2.1
  have hK := P.one_le_Ks
  have h₁ := ordinary_le (B := D.buffer.toBufferSlab) (prefixFace D hl v θ) D.buffer.charts
    P.one_le_Ks (prefix_density D hl v θ)
    (Buffer.SignedFace.tame_Btau (D.signed (bufferFace v θ))) (ordinarySum_le D (bufferFace v θ))
    (capHalf_le (selected D hl v θ).toSelection (carries D hl v θ))
    (gradient_le D (prefixFace D hl v θ))
  refine h₁.trans_eq ((collect_ordinary (by positivity) (by positivity) (by positivity)
    (by positivity)).trans (congrArg ENNReal.ofReal ?_))
  unfold ordinaryRow
  ring

include Hs hh hη in
/-- The hypotheses 1 to 5 on each face. -/
theorem face_bounds (hc : h + η ≤ (2*faceConst P B)⁻¹) :
    (prefixFace D hl v θ).Bounds (faceConst P B) h η P.profiles := by
  obtain ⟨k₁,k₂,k₃,k₄,k₅,k₆,k₇⟩ := faceConst_ge P Hs.bound.le
  have hη₀ : 0 ≤ η := D.size.1.le
  have mono {a : ℝ} (ha : a ≤ faceConst P B) :
      ENNReal.ofReal (a*η) ≤ ENNReal.ofReal (faceConst P B * η) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ha hη₀)
  have hi : (faceConst P B)⁻¹ ≤ 1/2 := by
    rw [one_div]
    exact inv_anti₀ two_pos k₁
  exact {
    small := hc
    slices := prefix_slices D hl v θ k₂
    lapse := fun z hz => by
      have h₁ := D.buffer.lapse z.1 hz.1 ((prefixFace D hl v θ).x z)
      exact ⟨hi.trans h₁.1,h₁.2.trans (one_le_two.trans k₁)⟩
    nullLapse := fun z hz => by
      have h₁ := (D.fields.2.2.1 z.1 hz.1 ((prefixFace D hl v θ).x z) θ).1
      exact ⟨hi.trans h₁.1,h₁.2.trans k₁⟩
    ordinary := (prefix_ordinary D hl v θ).trans (mono k₃)
    curvature := by
      refine (curvature_le (selected D hl v θ).toSelection (carries D hl v θ)).trans ?_
      rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul zero_le_two,← mul_assoc]
      exact mono k₄
    curvatureTrace := by
      refine (curvatureTrace_le (selected D hl v θ).toSelection (carries D hl v θ)).trans ?_
      rw [← ENNReal.ofReal_ofNat 4,← ENNReal.ofReal_mul zero_le_four,← mul_assoc]
      exact mono k₅
    velocity := fun ϑ hϑ => (velocity_le D _ ϑ hϑ).trans (ENNReal.ofReal_le_ofReal k₁)
    angular := fun ϑ hϑ => by
      refine (angular_le D _ P.one_le_Ks (prefix_density D hl v θ) ϑ hϑ).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity),← mul_assoc]
      exact mono k₆
    sharp := (sharp_le (selected D hl v θ) (carries D hl v θ) (prefix_slices D hl v θ k₂) hc
      (six_le D Hs hh hη hl v θ)).trans (mono k₇) }

end Curvature.Optical.MassiveShear.Prefix
