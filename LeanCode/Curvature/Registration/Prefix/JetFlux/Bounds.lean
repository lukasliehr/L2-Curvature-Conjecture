import Curvature.Registration.Prefix.JetFlux.Products

/-!
# Integrating the three contributions without changing faces

For `jet:flux`, every product is estimated in the unweighted face
norm. The order of the two lower jets sums to two less than the
differentiated order, so the sum vanishes at the first positive order.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Prefix.Jets.Setting
open JetFlux
open Angular (Sphere)
open Extension.Classical (Choices Setup)
universe u v w z a b
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow.{u,v,w,z} K v₀} {A : NormalizedInput.{a,b} s cStar Cext M η}
    {ι : Type*} {P : Family.Registered W F A.toSignedReference ι}
    {j : ℕ} {ηE ME : ℝ} (h : Setting A P j ηE ME)

variable (i : ι) (k : Fin 2) (θ : Sphere) (v : ℝ)
include h

theorem on_jet (q : ℕ) :
    let I := P.I i
    let C := P.comparison i
    OnSections C.setting.region (C.faces k θ v) (I.cap.R.sizeAt q ∘ I.cap.R.Y)
      (sliceFactor F ME * I.Y (q+1)) := by
  intro I C t ht
  have he (x : Harmonic.X) : (I.cap.R.sizeAt q ∘ I.cap.R.Y) (t,x) = ‖I.jetArray q (t,x)‖ := by
    rw [I.array_length,← I.cap.R.w_length]
    rfl
  simp_rw [he,eLpNorm_norm]
  exact (h.array_bound i q t ht).four (k,θ,v)

theorem connection_size (q : ℕ) :
    let I := P.I i
    eLpNorm (fun x => connectionTerm I.cap.R q x.val) 2 (ν I k θ v) ≤
      (coefficientFactor F * sliceFactor F ME) * I.Y (q+1) := by
  intro I
  rw [mul_assoc]
  exact product I (P.comparison i) k θ v I.cap.R.full_smooth.cont (size_continuous I.cap.R q)
    (on_connection I (P.comparison i) k θ v h.small) (h.on_jet i k θ v q)

theorem products_size (q : ℕ) :
    let I := P.I i
    eLpNorm (fun x => products I.cap.R q x.val) 2 (ν I k θ v) ≤
      sliceFactor F ME ^ 2 * ∑ d ∈ Finset.range q, I.Y (d+1) * I.Y (q-d) := by
  intro I
  let R := I.cap.R
  let U := (I.cap.B.phases k).face θ v
  let f (d : ℕ) (x : U) := R.sizeAt d x.val * R.sizeAt (q-1-d) x.val
  have hm (d) : AEStronglyMeasurable (f d) (ν I k θ v) :=
    ((size_continuous R d).mul (size_continuous R (q-1-d))).measurable.comp
      measurable_subtype_coe |>.aestronglyMeasurable
  have he : (fun x : U => products R q x.val) = ∑ d ∈ Finset.range q, f d := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [he,Finset.mul_sum]
  refine (eLpNorm_sum_le (fun d _ => hm d) (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
    (Finset.sum_le_sum fun d hd => ?_)
  have hd' := Finset.mem_range.mp hd
  refine (product I (P.comparison i) k θ v (size_continuous R d)
    (size_continuous R (q-1-d)) (h.on_jet i k θ v d) (h.on_jet i k θ v (q-1-d))).trans_eq ?_
  rw [show q-1-d+1 = q-d by omega,sq,mul_mul_mul_comm]

theorem slot_bound (q : ℕ) :
    let I := P.I i
    I.slotFlux (q+1) (I.cap.B.phases k) θ v ≤
      ENNReal.ofReal (pointFactor q) *
        (lapseFactor * I.Y (q+1) + (coefficientFactor F * sliceFactor F ME) * I.Y (q+1) +
          sliceFactor F ME ^ 2 * ∑ d ∈ Finset.range q, I.Y (d+1) * I.Y (q-d)) := by
  intro I
  let R := I.cap.R
  let Q := I.cap.B.phases k
  let D := faceDerivative Q θ q ∘ (Subtype.val : Q.face θ v → R.M)
  let A₁ := connectionTerm R q ∘ (Subtype.val : Q.face θ v → R.M)
  let B₁ := products R q ∘ (Subtype.val : Q.face θ v → R.M)
  let μ := ν I k θ v
  have hd : AEStronglyMeasurable D μ :=
    ((direction_continuous Q θ q).measurable.comp measurable_subtype_coe).aestronglyMeasurable
  have ha : AEStronglyMeasurable A₁ μ :=
    ((connection_continuous R q).measurable.comp measurable_subtype_coe).aestronglyMeasurable
  have hb : AEStronglyMeasurable B₁ μ :=
    ((product_continuous R q).measurable.comp measurable_subtype_coe).aestronglyMeasurable
  have hl (x : Q.face θ v) :
      ‖Regional.length R (R.insertL (q+1) Q θ) x.val‖ ≤ pointFactor q * ‖(D + A₁ + B₁) x‖ := by
    rw [Real.norm_of_nonneg (Regional.length_nonneg _ _ _)]
    exact (pointwise Q θ x.val q).trans
      (mul_le_mul_of_nonneg_left (Real.le_norm_self _) (point_nonneg q))
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall hl) 2).trans (mul_le_mul_right ?_ _)
  have he : (1:ℝ≥0∞) ≤ 2 := by norm_num
  exact (eLpNorm_add_le (hd.add ha) hb he).trans (add_le_add
    ((eLpNorm_add_le hd ha he).trans (add_le_add (derivative_size I k θ v q)
      (h.connection_size i k θ v q))) (h.products_size i k θ v q))

end Curvature.Registration.Prefix.Jets.Setting
