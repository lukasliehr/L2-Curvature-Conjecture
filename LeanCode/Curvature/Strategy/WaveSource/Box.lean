import Curvature.Optical.Buffer.Angular.PhaseBox
import Curvature.ProductSlab.Completed.WaveBridge
import Curvature.Strategy.Provisional.WaveFlux.Strip

/-!
# The wave operator in normal labels

For `st:fd152-4:source`. On a closed strip of the provisional product the wave operator of the
labelled data is the one of the normal product. Both are the trace of the covariant Hessian in the
adapted frame, and constant vectors of the normal labels are smooth fields of the strip.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.WaveSource

open Angular (Space)
open Connection (sign)
open Optical
open Optical.AngularGeometry (NormalSlab)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open ProductSlab (Window strip_scalar)
open Provisional
open Provisional.WaveFlux (strip strip_field frame_labels)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

/-- The field of the strip with constant components in the normal labels. -/
def constantField {J : Time.Domain} (Y : Event) (q : J × Space) : TangentSpace A q :=
  (incl_invertible q).choose.symm Y

theorem constantField_labels {J : Time.Domain} (Y : Event) (q : J × Space) :
    dι q (constantField Y q) = Y := by
  have h := (incl_invertible q).choose_spec
  exact (DFunLike.congr_fun h.symm _).trans ((incl_invertible q).choose.apply_symm_apply Y)

/-- The covariant Hessian in the normal labels, with the derivatives within the slab. -/
theorem hessian_slab {J : Time.Domain} (P : SlabMetric J) {f : Event → ℝ}
    (hf : ContDiffOn ℝ ∞ f P.slab) (hφ : SmoothScalar A (f ∘ incl : J × Space → ℝ))
    (q : J × Space) (X Y : TangentSpace A q) :
    Connection.hessian P.lorentzian.toSmoothMetric (f ∘ incl) q X Y =
      fderivWithin ℝ (fun p => fderivWithin ℝ f P.slab p (dι q Y)) P.slab (incl q) (dι q X) -
        fderivWithin ℝ f P.slab (incl q) (P.cov (fun _ => dι q Y) (incl q) (dι q X)) := by
  let Y₀ : Event := dι q Y
  have hY : constantField Y₀ q = Y :=
    (incl_invertible q).injective (constantField_labels Y₀ q)
  have hc : Slab.Smooth J.carrier fun _ : Event => Y₀ := fun z hz =>
    Slab.germ_iff.mpr ⟨univ,fun _ => Y₀,isOpen_univ,mem_univ _,contDiffOn_const,fun _ _ => rfl⟩
  have hF : SmoothField A fun q : J × Space => constantField Y₀ q :=
    SlabMetric.smooth_field hc (constantField_labels Y₀)
  have hd (q' : J × Space) : Connection.D A (constantField Y₀) (f ∘ incl) q' =
      fderivWithin ℝ f P.slab (incl q') Y₀ := by
    refine (SlabMetric.restrict_deriv (P := P)
      ((hf _ ⟨q'.1.property,mem_univ _⟩).differentiableWithinAt (by simp)) _).trans ?_
    rw [constantField_labels]
  have hg : ContDiffOn ℝ ∞ (fun p => fderivWithin ℝ f P.slab p Y₀) P.slab :=
    (hf.fderivWithin P.unique (by simp)).clm_apply contDiffOn_const
  have h := Connection.hessian_apply P.lorentzian.toSmoothMetric hφ hF q X
  rw [hY] at h
  refine h.trans (congrArg₂ (· - ·) ?_ ?_)
  · rw [show Connection.D A (constantField Y₀) (f ∘ incl) =
      (fun p => fderivWithin ℝ f P.slab p Y₀) ∘ (incl : J × Space → Event) from funext hd]
    exact SlabMetric.restrict_deriv (P := P)
      ((hg _ ⟨q.1.property,mem_univ _⟩).differentiableWithinAt (by simp)) X
  · refine (SlabMetric.restrict_deriv (P := P)
      ((hf _ ⟨q.1.property,mem_univ _⟩).differentiableWithinAt (by simp)) _).trans ?_
    rw [SlabMetric.connection hc (constantField_labels Y₀)]

variable {S d : ℝ} (G : Geometry S d) {W : Window S}

private theorem hessian_congr {g g' : BilinearField A (W.J × Space)} (h : g = g')
    (hg : SmoothMetric A g) (hg' : SmoothMetric A g') (f : W.J × Space → ℝ) (q : W.J × Space) :
    Connection.hessian hg f q = Connection.hessian hg' f q := by
  subst h
  rfl

variable {f : Event → ℝ} (hf : ContDiffOn ℝ ∞ f (Slab.side W.J.carrier Space))
include hf

/-- The covariant Hessian of the labelled strip. -/
theorem hessian_labels (q : W.J × Space) (X Y : TangentSpace A q) :
    Connection.hessian (G.labelled.setting W).metric.toSmoothMetric (f ∘ incl) q X Y =
      fderivWithin ℝ (fun p => fderivWithin ℝ f (strip G W).slab p (dι q Y)) (strip G W).slab
          (incl q) (dι q X) - fderivWithin ℝ f (strip G W).slab (incl q)
        ((strip G W).cov (fun _ => dι q Y) (incl q) (dι q X)) := by
  have h := hessian_slab (strip G W) hf (strip_scalar hf) q X Y
  rwa [hessian_congr (strip_field G W) _ (G.labelled.setting W).metric.toSmoothMetric] at h

omit hf in
/-- The Hessian of the restricted normal product. -/
theorem hessian_product (hs : W.J.carrier ⊆ G.times.carrier) (p X Y : Event) :
    Buffer.hessian (G.product.subslab hs) f p X Y =
      fderivWithin ℝ (fun p => fderivWithin ℝ f (strip G W).slab p Y) (strip G W).slab p X -
        fderivWithin ℝ f (strip G W).slab p ((strip G W).cov (fun _ => Y) p X) := by
  have h : (G.product.subslab hs).cov p (fun _ => Y) X = (strip G W).cov (fun _ => Y) p X :=
    NormalSlab.cov_space _ _ _
  rw [Buffer.hessian,h]
  rfl

/-- The wave operator of the labelled strip is the one of the normal product. -/
theorem box_labels (hs : W.J.carrier ⊆ G.times.carrier) (q : W.J × Space) :
    (G.labelled.setting W).box (f ∘ incl) q =
      SlabCalculus.box (G.product.subslab hs) f (incl q) := by
  have hp : (incl q).1 ∈ W.J.carrier := q.1.property
  have hb := Buffer.box_basis (D := G.product.subslab hs) hf hp (G.frame (incl q)) (ε := sign)
    Connection.sign_mul fun i j => G.ortho (incl q) ⟨hs hp,mem_univ _⟩ i j
  refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (sign i * ·) ?_) hb.symm
  rw [hessian_labels G hf q,hessian_product,frame_labels]
  rfl

end Curvature.Strategy.WaveSource
