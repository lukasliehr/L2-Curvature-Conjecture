import Curvature.Strategy.FaceRecords.Basic
import Curvature.Connection.Entries.Acceleration
import Curvature.Optical.SignedFaces.OpticalTraces
import Curvature.Strategy.Provisional.Ordinary.Energies

/-!
# The fields of the signed faces in the fixed face charts

For `st:fd152-4:traces`. The angular record of a prefix supplies the signed faces of
`st:fd149-2:faces` on the uniform product of the inputs. Their first and second order fields are
compared with the fields of fixed face charts for the same phase, at every point of the closed slab:
the null second form, the screen part of the second form, the covectors `κ, κ̄, ζ` and the scalars
`d, ν`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.NormalFoliation Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

attribute [local instance] Curvature.Time.Domain.charts Curvature.Time.Domain.manifold

namespace Curvature.Optical.Lapse.UniformProduct

open Angular (Space)
open NormalizedPhase.Interval
open NormalizedPhase.Product (cutClock cut_clock)

local notation "A" => NormalizedPhase.Interval.model

variable {S Λ : ℝ} (D : UniformProduct S Λ)

/-- **The acceleration of the slices.** `g(D_T T,Y) = Y(log n)` for vectors Y tangent to a slice. -/
theorem accel_log (q : D.times × Space) {y : TangentSpace A q}
    (hy : mvfderiv A (cutClock D.times) q y = 0) : D.accel q y =
      mvfderiv A (fun p => Real.log (Curvature.lapse A D.field (cutClock D.times) p)) q y := by
  rw [Strichartz.spatial_expand D.setting hy,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul]
  exact congrArg _ (D.setting.acceleration_log i q)

/-- The acceleration in the coordinates of the slab. -/
theorem accel_slab (q : D.times × Space) {y : TangentSpace A q} {w : Space}
    (hy : dι q y = (0,w)) : D.accel q y =
      fderivWithin ℝ (fun p => Real.log (D.n p)) (slab S) (incl q) (0,w) := by
  have h₀ : mvfderiv A (cutClock D.times) q y = 0 := by
    rw [ProductSlab.clock_deriv q y,hy]
  have he : (fun p => Real.log (Curvature.lapse A D.field (cutClock D.times) p)) =
      (fun p => Real.log (D.n p)) ∘ incl := funext fun p => congrArg Real.log (D.lapse_eq p)
  rw [D.accel_log q h₀,he,← hy]
  exact D.slabMetric.restrict_deriv (((D.lapse_smooth _ (Framed.incl_slab q)).differentiableWithinAt
    (by simp)).log (D.n_pos (Framed.incl_slab q)).ne') y

end Curvature.Optical.Lapse.UniformProduct

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Bel (ChartPoint ChartSpace)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.Lapse (Framed UniformProduct slab)
open Optical.NormalData (Event Sign)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock cut_clock)

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S d : ℝ} {c : Extension.Classical.Choices} {A₁ : Extension.Classical.Setup c}
    {p : Parameters A₁} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes} {I : Inputs P D hs S d z} {Λ K₀ : ℝ}

namespace AngularRecord

variable (R : AngularRecord I K₀) (hc : Compared I.toFramed Λ) (σ : Sign) (θ : Sphere)

/-- The normal of the signed face is the transported normal `V_σ`. -/
theorem link_V (q : I.times × Space) :
    dι q ((R.signedFaces hc).V σ θ q) = (0,I.transported.V σ (incl q) θ) := by
  have h : (R.signedFaces hc).V σ θ q = σ.val • (I.phases.strichartz σ).N q θ :=
    (R.signedFaces hc).U_N σ q θ
  rw [h,map_smul,I.phases.strichartz_N σ I.time I.vacuum I.maximal q θ]
  refine Prod.ext (mul_zero _) ?_
  exact (smul_smul _ _ _).trans ((congrArg (· • I.transported.V σ (incl q) θ)
    (sign_square σ)).trans (one_smul ℝ _))

/-- The null lapse of the signed face is the transported null lapse. -/
theorem link_b (q : I.times × Space) :
    (R.signedFaces hc).b σ θ q = I.transported.b σ (incl q) θ :=
  (congrFun ((R.signedFaces hc).U_b σ q) θ).trans
    (I.phases.strichartz_b σ I.time I.vacuum I.maximal q θ)

/-- The normal of the slices in the coordinates of the slab. -/
theorem link_T (q : I.times × Space) : dι q ((I.uniform hc).unit q) = I.T (incl q) :=
  I.slabMetric.normal_eq q

/-- The generator `T + V` in the coordinates of the slab. -/
theorem link_L (q : I.times × Space) :
    dι q ((R.signedFaces hc).L σ θ q) = I.T (incl q) + (0,I.transported.V σ (incl q) θ) :=
  ((dι q).map_add _ _).trans (congrArg₂ (· + ·) (link_T hc q) (R.link_V hc σ θ q))

/-- The incoming direction `T - V` in the coordinates of the slab. -/
theorem link_B (q : I.times × Space) :
    dι q ((R.signedFaces hc).B σ θ q) = I.T (incl q) - (0,I.transported.V σ (incl q) θ) :=
  ((dι q).map_sub _ _).trans (congrArg₂ (· - ·) (link_T hc q) (R.link_V hc σ θ q))

section Charts

variable {a K : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hm : (1 + 2 * √2) * z.m ≤ a)

local notation "𝓑" => I.lapseData hc ha hm

/-- The second form of the slices in the coordinates of the slab. -/
theorem link_second (q : I.times × Space) {x y : TangentSpace A q} {u w : Space}
    (hx : dι q x = (0,u)) (hy : dι q y = (0,w)) :
    (I.uniform hc).second q x y = (𝓑).product.k (incl q) u w := by
  have hd := Framed.field_derivative I.slab_smooth_T I.slabMetric.normal_eq q x
  have h : (I.uniform hc).second q x y =
      -I.metric (incl q) (dι q ((I.uniform hc).nabla (I.uniform hc).unit q x)) (dι q y) := rfl
  rw [h,(𝓑).product_k,(𝓑).k_pair]
  refine congrArg Neg.neg ?_
  rw [hy]
  refine congrArg (fun e => I.metric (incl q) e (0,w)) (hd.trans ?_)
  rw [hx]
  rfl

/-- The acceleration of the slices in the coordinates of the slab. -/
theorem link_accel (q : I.times × Space) {y : TangentSpace A q} {w : Space}
    (hy : dι q y = (0,w)) :
    (I.uniform hc).accel q y = FixedFace.acceleration 𝓑 (incl q) w :=
  (I.uniform hc).accel_slab q hy

variable (F : FixedFace.Charts (I.lapseData hc ha hm) K) (hF : F.U = fun y => I.transported.v σ y θ)
include hF

theorem chart_V (q : I.times × Space) :
    FixedFace.V 𝓑 F.U (incl q) = I.transported.V σ (incl q) θ := by
  rw [hF]
  exact I.lapse_V hc ha hm (Framed.incl_slab q)

theorem link_normal (q : I.times × Space) :
    dι q ((R.signedFaces hc).V σ θ q) = (0,FixedFace.V 𝓑 F.U (incl q)) := by
  rw [chart_V hc σ θ ha hm F hF,R.link_V hc]

/-- The covector `κ` in the coordinates of the slab. -/
theorem link_kappa (q : I.times × Space) {y : TangentSpace A q} {w : Space}
    (hy : dι q y = (0,w)) : (R.signedFaces hc).kappa σ θ q y = F.kappa (incl q) w :=
  link_second hc ha hm q (R.link_normal hc σ θ ha hm F hF q) hy

theorem link_kappaBar (q : I.times × Space) {y : TangentSpace A q} {w : Space}
    (hy : dι q y = (0,w)) : (R.signedFaces hc).kappaBar σ θ q y = F.kappaBar (incl q) w :=
  congrArg₂ (· - ·) (R.link_kappa hc σ θ ha hm F hF q hy) (link_accel hc ha hm q hy)

/-- The scalar `d` in the coordinates of the slab. -/
theorem link_d (q : I.times × Space) : (R.signedFaces hc).d σ θ q = F.deltaMinus (incl q) :=
  congrArg₂ (· - ·) (R.link_kappa hc σ θ ha hm F hF q (R.link_normal hc σ θ ha hm F hF q))
    (link_accel hc ha hm q (R.link_normal hc σ θ ha hm F hF q))

/-- The scalar `ν` in the coordinates of the slab. -/
theorem link_nu (q : I.times × Space) : (R.signedFaces hc).nu σ θ q = F.deltaPlus (incl q) := by
  have h₁ := R.link_d hc σ θ ha hm F hF q
  have h₂ := link_accel hc ha hm q (R.link_normal hc σ θ ha hm F hF q)
  rw [SignedFaces.nu,h₁,h₂,FixedFace.Charts.deltaMinus,FixedFace.Charts.deltaPlus,
    FixedFace.Charts.accNormal]
  ring

/-- The covector `ζ` in the coordinates of the slab. -/
theorem link_zeta (q : I.times × Space) {y : TangentSpace A q} {w : Space}
    (hy : dι q y = (0,w)) : (R.signedFaces hc).zeta σ θ q y = F.zeta (incl q) w := by
  refine congrArg₂ (· + ·) (R.link_kappa hc σ θ ha hm F hF q hy) ?_
  have he : (fun q => Real.log ((R.signedFaces hc).b σ θ q)) =
      (fun p => Real.log (FixedFace.b 𝓑 F.U p)) ∘ incl := funext fun q => by
    refine congrArg Real.log ((R.link_b hc σ θ q).trans ?_)
    rw [hF]
    exact (I.lapse_b hc ha hm (Framed.incl_slab q)).symm
  rw [he]
  refine (I.slabMetric.restrict_deriv
    ((F.log_b_smooth _ (Framed.incl_slab q)).differentiableWithinAt (by simp)) y).trans ?_
  rw [hy]
  rfl

/-- The null second form in the coordinates of the slab. -/
theorem link_chi (q : I.times × Space) {x y : TangentSpace A q} {u w : Space}
    (hx : dι q x = (0,u)) (hy : dι q y = (0,w)) :
    (R.signedFaces hc).chi σ θ q x y = F.nullForm (incl q) u w := by
  have hL (q : I.times × Space) :
      dι q ((R.signedFaces hc).L σ θ q) = FixedFace.L 𝓑 F.U (incl q) := by
    rw [R.link_L hc,← chart_V hc σ θ ha hm F hF]
    rfl
  have hd := Framed.field_derivative F.L_smooth hL q x
  have h : (R.signedFaces hc).chi σ θ q x y =
      I.metric (incl q) (dι q ((I.uniform hc).nabla ((R.signedFaces hc).L σ θ) q x)) (dι q y) := rfl
  rw [h,hy]
  refine (congrArg (fun e => I.metric (incl q) e (0,w)) hd).trans ?_
  rw [hx]
  rfl

end Charts

end AngularRecord

end Curvature.Strategy.Provisional
