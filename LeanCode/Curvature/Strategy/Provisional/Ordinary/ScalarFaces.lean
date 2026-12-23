import Curvature.Strategy.Provisional.Ordinary.Flux
import Curvature.Strategy.Provisional.Ordinary.ScalarPremise

/-!
# The section gradient of a scalar on the product

For `st:fd152-4:scalar`. On the manifold `[0,S] × ℝ³` the gradient of a scalar φ along the sections
of the levels of a signed phase is the projection of `∇φ`. Its length is the screen length of
`d_Pφ`, so the norm of the section gradient on a level is the bulk norm of `d_Pφ` on the face.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Optical
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab
open Optical.Lapse (Framed slab)
open Optical.NormalData (Event Sign)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S : ℝ} {B : Framed S} (Q : PhasePair B) (hS : S ≤ 1) (hv : B.Vacuum) (hm : B.Maximal)
    (σ : Sign) (θ : Sphere)

/-- The unit normal of the sections in the two descriptions. -/
theorem normal_transported (q : B.times × Space) : dι q ((Q.signed σ θ).null.N q) =
    ((Q.transported hS hv hm).phase σ).N (incl q) θ := by
  have h : B.T (incl q) + dι q ((Q.signed σ θ).null.N q) =
      B.T (incl q) + ((Q.transported hS hv hm).phase σ).N (incl q) θ := by
    refine Eq.trans ?_ (generator_eq Q hS hv hm σ θ (p := incl q) q.1.property).symm
    refine Eq.trans ?_ (Q.signed_L σ θ q)
    exact (congrArg (· + dι q ((Q.signed σ θ).null.N q)) (B.slabMetric.normal_eq q).symm).trans
      (map_add (dι q) _ _).symm
  exact add_left_cancel h

/-- The spatial gradient of a scalar as a vector tangent to the slices. -/
def gradVector (B : Framed S) (φ : Event → ℝ) (p : Event) : Event := (0,B.product.grad p φ)

theorem gradVector_pair {φ : Event → ℝ} {p : Event} (hp : p ∈ slab S)
    (hφ : DifferentiableWithinAt ℝ φ (slab S) p) {X : Event} (hX : X.1 = 0) :
    B.metric p (gradVector B φ p) X = fderivWithin ℝ φ (slab S) p X := by
  have h₁ : B.metric p (gradVector B φ p) X = B.g p (B.product.grad p φ) X.2 := by
    rw [B.metric_apply]
    simp only [gradVector,mul_zero,zero_mul,zero_add]
  rw [h₁,space_pair B hp hφ]
  exact congrArg (fderivWithin ℝ φ (slab S) p) (show ((0:ℝ),X.2) = X from Prod.ext hX.symm rfl)

/-- The section gradient is the screen projection of the spatial gradient. -/
theorem angular_transported {φ : Event → ℝ} (q : B.times × Space)
    (hφ : DifferentiableWithinAt ℝ φ (slab S) (incl q)) :
    dι q ((Q.signed σ θ).null.angular (φ ∘ incl) q) =
      ((Q.transported hS hv hm).phase σ).proj (incl q) θ (gradVector B φ (incl q)) := by
  let T := Q.transported hS hv hm
  have hl := (T.phase σ).laws (p := incl q) (θ := θ) q.1.property (mem_univ θ)
  have hwT : B.metric (incl q) (gradVector B φ (incl q)) (B.T (incl q)) = 0 :=
    (hl.symm _ _).trans ((B.normal _ (gradVector B φ (incl q))).trans (mul_zero _))
  have h₁ : dι q (Coarea.sliceGradient NormalizedPhase.Interval.model B.field
      (NormalizedPhase.Product.cutClock B.times) (φ ∘ incl) q) = gradVector B φ (incl q) :=
    slice_gradient hφ
  have h₂ := normal_transported Q hS hv hm σ θ q
  have h₃ : (T.phase σ).proj (incl q) θ (gradVector B φ (incl q)) = gradVector B φ (incl q) +
      B.metric (incl q) (gradVector B φ (incl q)) (B.T (incl q)) • B.T (incl q) -
        B.metric (incl q) (gradVector B φ (incl q)) ((T.phase σ).N (incl q) θ) •
          (T.phase σ).N (incl q) θ := rfl
  rw [h₃,hwT,zero_smul,add_zero,Coarea.NullSetting.angular,map_sub,map_smul]
  refine congrArg₂ (· - ·) h₁ (congrArg₂ (· • ·) ?_ h₂)
  exact congrArg₂ (fun a b : Event => B.metric (incl q) a b) h₁ h₂

/-- The length of the section gradient is the screen length of `d_Pφ`. -/
theorem angularLength_size {φ : Event → ℝ} (q : B.times × Space)
    (hφ : DifferentiableWithinAt ℝ φ (slab S) (incl q)) :
    (Q.signed σ θ).null.angularLength (φ ∘ incl) q =
      ((Q.transported hS hv hm).phase σ).size (incl q) θ
        (gradField (Q.transported hS hv hm) σ θ φ (incl q)) := by
  let T := Q.transported hS hv hm
  have hp : (incl q).1 ∈ Icc 0 S := q.1.property
  have hz : incl q ∈ slab S := ⟨hp,mem_univ _⟩
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  obtain ⟨e,he⟩ := PhaseSlab.exists_frame (T.phase σ) (p := incl q) hp hθ
  have hl := (T.phase σ).laws hp hθ
  have hs : (T.phase σ).ScreenPair (incl q) θ e := by
    refine ⟨fun a => ?_,he.ortho⟩
    have hm := he.mem a
    exact ⟨(hl.symm _ _).trans hm.1,(hl.symm _ _).trans hm.2⟩
  have h₀ (a : Bel.Null.Index) : (e a).1 = 0 := by
    have h : -B.n (incl q) * (e a).1 = 0 := (B.normal _ (e a)).symm.trans (hs.mem a).1
    exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (B.n_pos hz).ne')
  have hd (a c : Bel.Null.Index) : B.metric (incl q) (e a) (e c) = if a = c then 1 else 0 :=
    hs.pair a c
  have hf (a : Bel.Null.Index) : (T.phase σ).gradP θ φ (incl q) (e a) =
      B.metric (incl q) (gradVector B φ (incl q)) (e a) :=
    (congrArg (diff B.times φ (incl q)) (hs.fix hp hθ a)).trans
      (gradVector_pair hz hφ (h₀ a)).symm
  have hr : (T.phase σ).size (incl q) θ (gradField T σ θ φ (incl q)) =
      √(∑ a, B.metric (incl q) (gradVector B φ (incl q)) (e a) ^ 2) := by
    rw [gradField,hs.size_one hp hθ]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun a _ => congrArg (· ^ 2) (hf a))
  have ha : dι q ((Q.signed σ θ).null.angular (φ ∘ incl) q) =
      ∑ a, B.metric (incl q) (gradVector B φ (incl q)) (e a) • e a :=
    (angular_transported Q hS hv hm σ θ q hφ).trans (hs.proj hp hθ _)
  have hn : (Q.signed σ θ).null.angularLength (φ ∘ incl) q =
      √(B.metric (incl q) (dι q ((Q.signed σ θ).null.angular (φ ∘ incl) q))
        (dι q ((Q.signed σ θ).null.angular (φ ∘ incl) q))) := rfl
  refine Eq.trans ?_ hr.symm
  rw [hn,ha]
  refine congrArg Real.sqrt ?_
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,hd,smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [pow_two]

/-- The norm of the section gradient on a level is the bulk norm of `d_Pφ` on the face. -/
theorem level_gradient {φ : Event → ℝ} (hφ : ContDiffOn ℝ ∞ φ (slab S)) (c : ℝ) :
    eLpNorm ((Q.signed σ θ).null.angularLength (φ ∘ incl)) 2 (Q.face σ θ (σ.val*c)) =
      bulkNorm (Q.transported hS hv hm) σ θ c S 2 (gradField (Q.transported hS hv hm) σ θ φ) := by
  rw [bulkNorm,eLpNorm_face]
  refine congrArg (fun f => eLpNorm f 2 (Q.face σ θ (σ.val*c))) (funext fun q => ?_)
  exact angularLength_size Q hS hv hm σ θ q (hφ.differentiableOn (by simp) _ (incl_mem_slab q))

end Curvature.Strategy.Provisional
