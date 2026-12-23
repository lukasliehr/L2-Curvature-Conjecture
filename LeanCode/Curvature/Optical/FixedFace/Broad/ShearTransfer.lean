import Curvature.Optical.AngularGeometry.ShearBound
import Curvature.Optical.FixedFace.Broad.TransferSizes
import Curvature.Optical.FixedFace.Ordinary.Families

/-!
# Transport of the angular derivatives of χ and ζ

Step 1 of `st:first-angular:broad-transfer:main`. The coefficient `2|χ|+|d|` has small ray norm and
the source consists of section gradients, curvature components in the given flux and products of two
fields with small fourth norm. The estimate for C is proved first, since `|C|` enters the source for
Z with a coefficient of small ray norm. All constants depend on K and Λ alone, as the estimates run
over the family of all faces and directions.
-/

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal Manifold
noncomputable section

namespace Curvature.Optical.FixedFace

open AngularGeometry (PositivePhase one two)
open Bel (ChartPoint)
open Cylinder (Base domain)
open PlaneEnergy (rayNorm)
open Sharp (X)
open Sharp.Frame (SlabField Smooth)

/-- A face and an angular direction with the bound `angularCap`, and a number `e ≥ r`. The last
display is proved with this e, so that `e = h` and `e = C₀η` have the same constant. -/
structure TransferCase (K Λ : ℝ) where
  (s h η e : ℝ)
  I : FaceDirection K Λ s h η
  angularCap : I.capNorm ⊤ .p + (I.capNorm 2 .C + I.capNorm 2 .Z) ≤ ENNReal.ofReal (K*η)
  nonneg : 0 ≤ e
  ray : I.raySum ≤ ENNReal.ofReal e

namespace FaceDirection

variable {K Λ s h η : ℝ} (I : FaceDirection K Λ s h η)

theorem first_smooth (i : Fin 7) : Smooth s (I.first i) :=
  I.coords.listField_smooth I.level (full I.slab) i

theorem incoming_smooth : Smooth s I.incoming :=
  I.coords.onFace_smooth I.level (full I.slab) I.coords.incomingLapse_smooth

/-- The size `|α|+|β|+|ρ|+|σ|+|β̲|` on the face. -/
def curvature (y : Base) : ℝ := I.coords.curvatureSize I.level (full I.slab) y

theorem curvature_nonneg (y : Base) : 0 ≤ I.curvature y := by
  rw [curvature,Charts.curvatureSize]
  exact Finset.sum_nonneg fun i _ => I.coords.curvatureSizes_nonneg I.level (full I.slab) y i

theorem curvature_continuous : ContinuousOn I.curvature (domain s) :=
  I.coords.curvatureSize_continuous I.level (full I.slab)

theorem curvature_le : eLpNorm I.curvature 2 I.leaf.ν ≤ ENNReal.ofReal η :=
  (I.coords.curvatureSize_sum I.level (full I.slab)).trans (I.faceData I.σ I.a I.level).goodFlux

theorem rays_continuous : ContinuousOn I.rays (domain s) :=
  (((I.leaf.length_continuous (I.first_smooth 0)).add
    (I.leaf.length_continuous (I.first_smooth 4))).add
      (I.leaf.length_continuous (I.first_smooth 3))).add
        (I.leaf.length_continuous (I.first_smooth 1))

theorem rayNorm_le : rayNorm s I.rays ≤ I.raySum := by
  have c (i : Fin 7) := I.leaf.length_continuous (I.first_smooth i)
  refine (PlaneEnergy.rayNorm_add (((c 0).add (c 4)).add (c 3)) (c 1)).trans
    (add_le_add_left ((PlaneEnergy.rayNorm_add ((c 0).add (c 4)) (c 3)).trans
      (add_le_add_left (PlaneEnergy.rayNorm_add (c 0) (c 4)) _)) _)

theorem rayNorm_one : rayNorm s I.rays ≤ 1 := by
  refine (I.rayNorm_le.trans I.raySum_le).trans ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith [I.small.2])

/-- The source of the equation for C without the factor `|W|`. -/
def sourceC (y : Base) : ℝ :=
  I.leaf.length (I.leaf.gradient (I.first 0)) y + I.leaf.length (I.first 2) y *
    I.leaf.length (I.first 0) y + 5*(I.leaf.length (I.first 3) y*I.leaf.length (I.first 0) y) +
      3*I.curvature y

/-- The source of the equation for Z without the factor `|W|` and without C. -/
def sourceZ (y : Base) : ℝ :=
  I.leaf.length (I.leaf.gradient (I.first 1)) y + 2*(I.leaf.length (I.first 3) y *
    I.leaf.length (I.first 1) y) + I.leaf.length (I.first 0) y*I.leaf.length (I.first 6) y +
      I.leaf.length (I.first 0) y*I.leaf.length (I.first 4) y + 3*I.curvature y

section Point

variable {y : Base} (hy : y ∈ domain s)
include hy

theorem transport_C : I.leaf.length (I.leaf.DL I.faceC) y ≤
    2*(I.rays y*I.leaf.length I.faceC y) + K*I.sourceC y := by
  have hq := I.point_maps hy
  have hθ := mem_univ (α := Angular.Sphere) I.θ
  have hs := full I.slab
  have n {r : ℕ} (F : SlabField 0 r) := I.leaf.length_nonneg F y
  have hc (i : Fin 5) : 0 ≤ I.coords.curvatureSizes I.level hs y i :=
    I.coords.curvatureSizes_nonneg I.level hs y i
  have h : I.leaf.length (I.leaf.DL I.faceC) y ≤ (2*I.leaf.length (I.first 0) y +
      I.leaf.length (I.first 4) y)*I.leaf.length I.faceC y + I.length .W (I.point y)*
        (I.leaf.length (I.leaf.gradient (I.first 0)) y + (I.leaf.length (I.first 2) y +
          5*I.leaf.length (I.first 3) y)*I.leaf.length (I.first 0) y +
            3*I.coords.curvatureSizes I.level hs y 1) := by
    have h := PositivePhase.dchi_bound (P := I.wave) hq.1 hθ I.turn I.slab.product_vacuum
      (slabOrientation I.slab)
    rw [PositivePhase.DP₂,AngularGeometry.two_untwo] at h
    rw [I.faceC_DL hy,I.faceC_length hy,I.first_length hy 0,I.first_length hy 4,
      I.first_length hy 2,I.first_length hy 3]
    have e₁ : I.leaf.length (I.leaf.gradient (I.first 0)) y = _ :=
      (I.opposite.size_nabla_chi I.level hs hy).symm
    have e₂ := (I.opposite.size_curvature I.level hs hy).2.1
    rw [e₁,← e₂]
    exact h
  have hc₁ : I.coords.curvatureSizes I.level hs y 1 ≤ I.curvature y :=
    Finset.single_le_sum (fun i _ => hc i) (Finset.mem_univ 1)
  have h₁ : (2*I.leaf.length (I.first 0) y + I.leaf.length (I.first 4) y)*
      I.leaf.length I.faceC y ≤ 2*(I.rays y*I.leaf.length I.faceC y) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (n _)
    unfold rays
    linarith [n (I.first 0),n (I.first 1),n (I.first 3),n (I.first 4)]
  have h₂ := I.W_mul hy (x := I.leaf.length (I.leaf.gradient (I.first 0)) y +
    (I.leaf.length (I.first 2) y + 5*I.leaf.length (I.first 3) y)*I.leaf.length (I.first 0) y +
      3*I.coords.curvatureSizes I.level hs y 1) (T := I.sourceC y) (by
        unfold sourceC
        linarith) (by
        have hC : 0 ≤ I.curvature y := (hc 1).trans hc₁
        have := n (I.leaf.gradient (I.first 0))
        have := n (I.first 0)
        have := n (I.first 2)
        have := n (I.first 3)
        unfold sourceC
        positivity)
  linarith

/-- The equation for Z with the lengths on the face. -/
private theorem face_Z : I.leaf.length (I.leaf.DL I.faceZ) y ≤ (2*I.leaf.length (I.first 0) y +
    I.leaf.length (I.first 4) y)*I.leaf.length I.faceZ y + ((I.leaf.length (I.first 3) y +
      I.leaf.length (I.first 1) y)*I.leaf.length I.faceC y + I.length .W (I.point y)*
        (I.leaf.length (I.leaf.gradient (I.first 1)) y + 2*I.leaf.length (I.first 3) y*
          I.leaf.length (I.first 1) y + I.leaf.length (I.first 0) y*
            (I.leaf.length (I.first 6) y + I.leaf.length (I.first 4) y) +
          3*(I.coords.curvatureSizes I.level (full I.slab) y 0 +
            I.coords.curvatureSizes I.level (full I.slab) y 2 +
              I.coords.curvatureSizes I.level (full I.slab) y 3))) := by
  have hq := I.point_maps hy
  have hθ := mem_univ (α := Angular.Sphere) I.θ
  have h := PositivePhase.dzeta_bound (P := I.wave) hq.1 hθ I.turn I.slab.product_vacuum
    (slabOrientation I.slab)
  rw [PositivePhase.DP₁,AngularGeometry.one_unone] at h
  rw [I.faceZ_DL hy,I.faceZ_length hy,I.faceC_length hy,I.first_length hy 0,
    I.first_length hy 4,I.first_length hy 1,I.first_length hy 3,I.first_length hy 6]
  have e₁ : I.leaf.length (I.leaf.gradient (I.first 1)) y = _ :=
    (I.opposite.size_nabla_zeta I.level (full I.slab) hy).symm
  obtain ⟨e₂,-,e₃,e₄⟩ := I.opposite.size_curvature I.level (full I.slab) hy
  rw [e₁,← e₂,← e₃,← e₄]
  exact h

omit hy in
private theorem curvature_three : 0 ≤ I.coords.curvatureSizes I.level (full I.slab) y 0 +
    I.coords.curvatureSizes I.level (full I.slab) y 2 +
      I.coords.curvatureSizes I.level (full I.slab) y 3 ∧
    I.coords.curvatureSizes I.level (full I.slab) y 0 +
      I.coords.curvatureSizes I.level (full I.slab) y 2 +
        I.coords.curvatureSizes I.level (full I.slab) y 3 ≤ I.curvature y := by
  have hc (i : Fin 5) : 0 ≤ I.coords.curvatureSizes I.level (full I.slab) y i :=
    I.coords.curvatureSizes_nonneg I.level (full I.slab) y i
  refine ⟨add_nonneg (add_nonneg (hc 0) (hc 2)) (hc 3),?_⟩
  rw [curvature,Charts.curvatureSize,Fin.sum_univ_five]
  linarith [hc 1,hc 4]

theorem transport_Z : I.leaf.length (I.leaf.DL I.faceZ) y ≤
    2*(I.rays y*I.leaf.length I.faceZ y) + (I.rays y*I.leaf.length I.faceC y +
      K*I.sourceZ y) := by
  have h := I.face_Z hy
  obtain ⟨hC,hc₁⟩ := I.curvature_three (y := y)
  have n {r : ℕ} (F : SlabField 0 r) := I.leaf.length_nonneg F y
  have g₁ := n (I.leaf.gradient (I.first 1))
  have g₂ := n I.faceC
  have g₃ := n I.faceZ
  have n₀ := n (I.first 0)
  have n₁ := n (I.first 1)
  have n₃ := n (I.first 3)
  have n₄ := n (I.first 4)
  have n₆ := n (I.first 6)
  have hw := I.length_nonneg .W (I.point y)
  have hW := I.W_size hy
  rw [rays,sourceZ]
  generalize I.coords.curvatureSizes I.level (full I.slab) y 0 +
    I.coords.curvatureSizes I.level (full I.slab) y 2 +
      I.coords.curvatureSizes I.level (full I.slab) y 3 = c at *
  generalize I.leaf.length (I.leaf.gradient (I.first 1)) y = a at *
  generalize I.leaf.length (I.leaf.DL I.faceZ) y = d at *
  generalize I.leaf.length I.faceC y = u at *
  generalize I.leaf.length I.faceZ y = v at *
  generalize I.leaf.length (I.first 0) y = x₀ at *
  generalize I.leaf.length (I.first 1) y = x₁ at *
  generalize I.leaf.length (I.first 3) y = x₃ at *
  generalize I.leaf.length (I.first 4) y = x₄ at *
  generalize I.leaf.length (I.first 6) y = x₆ at *
  generalize I.length .W (I.point y) = w at *
  generalize I.curvature y = R at *
  refine h.trans (add_le_add ?_ (add_le_add ?_ ?_))
  · nlinarith [mul_nonneg n₀ g₃,mul_nonneg n₁ g₃,mul_nonneg n₃ g₃,mul_nonneg n₄ g₃]
  · nlinarith [mul_nonneg n₀ g₂,mul_nonneg n₄ g₂]
  · refine mul_le_mul hW (by linarith) (by positivity) (hw.trans hW)

end Point

end FaceDirection

end Curvature.Optical.FixedFace
