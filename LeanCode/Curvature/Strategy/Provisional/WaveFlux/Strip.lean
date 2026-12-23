import Curvature.Optical.Alignment.Component
import Curvature.Optical.PhaseSlab.SecondForm
import Curvature.Optical.SignedFaces.Extensions
import Curvature.ProductSlab.Regions.Currents
import Curvature.Strategy.Provisional.Data
import Curvature.Strategy.Provisional.WaveFlux.Current
import Curvature.Terminal.FrameCover.Local

/-!
# The energy current in normal labels

For `st:fd152-2:wave-flux`. On a closed strip `[r,s] × ℝ³` of the provisional product the metric of
the labelled data is the one of the slab. The energy current of a smooth scalar has smooth
components in the normal labels, up to the two caps, and its divergence computed there is minus the
bulk term of the energy identity.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional.WaveFlux

open Angular (Space)
open Atoms (Test stress bulk differentialSupport)
open Bel (ChartSmooth)
open Chart (traceL traceL_eq_of_intertwines)
open Connection (sign)
open Optical
open Optical.AngularGeometry (NormalSlab)
open Optical.AngularGeometry.NormalSlab (SmoothVector)
open Optical.Lapse (Framed slab)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Optical.ReferenceCut (cut_deriv incl_cut)
open ProductSlab (Window)
open SlabMetric (points points_mem scalar_extends)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S d : ℝ} (G : Geometry S d) (W : Window S)

/-- The product over a closed window, with all derivatives within the window. -/
def strip : SlabMetric W.J := Terminal.narrow G.slabMetric W.lt W.sub

theorem strip_metric (p : Event) : (strip G W).metric p = G.metric p := rfl

/-- The metric of the window is the one of the slab. -/
theorem strip_field : (strip G W).field = G.labelled.metric W := by
  funext q
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  refine (SlabMetric.field_apply u v).trans ?_
  change G.metric (incl q) (dι q u) (dι q v) =
    G.metric (incl q) (dι _ (mfderiv A A (G.labelled.into W) q u))
      (dι _ (mfderiv A A (G.labelled.into W) q v))
  rw [cut_deriv,cut_deriv]

variable {G W}

theorem metric_labels (q : W.J × Space) (u v : TangentSpace A q) :
    G.labelled.metric W q u v = G.metric (incl q) (dι q u) (dι q v) := by
  rw [← strip_field]
  exact SlabMetric.field_apply u v

/-- The adapted frame in the normal labels. -/
theorem frame_labels (q : W.J × Space) (a : Fin 4) :
    dι q ((G.labelled.setting W).e a q) = G.e a (incl q) := by
  have h := congrArg (dι (G.labelled.into W q)) (G.labelled.setting_frame W q a)
  rw [cut_deriv] at h
  exact h.trans (Framed.dι_e (hm := G.maximal) (G.labelled.into W q) a)

/-- The normal in the normal labels. -/
theorem normal_labels (q : W.J × Space) :
    dι q ((G.labelled.setting W).e 0 q) = G.T (incl q) :=
  (frame_labels q 0).trans (G.adapted _ ⟨W.sub q.1.property,mem_univ _⟩)

variable (G W)

/-- The first time of the window. -/
def first : W.J := ⟨W.a,left_mem_Icc.mpr W.lt.le⟩

/-- The components of the energy current in the normal labels. -/
def currentField (f : W.J × Space → ℝ) (z : Event) : Event :=
  ∑ a : Fin 4, (-(sign a * stress (g := G.labelled.metric W) f (points (first W) z)
    ((G.labelled.setting W).e 0 (points (first W) z))
      ((G.labelled.setting W).e a (points (first W) z)))) • G.e a z

variable {G W} {f : W.J × Space → ℝ}

theorem points_strip (q : W.J × Space) : points (first W) (incl q) = q :=
  SlabMetric.points_incl _ q

/-- The components are those of the current of the labelled strip. -/
theorem current_labels (f : W.J × Space → ℝ) (q : W.J × Space) :
    dι q (current (G.labelled.setting W) f q) = currentField G W f (incl q) := by
  conv_lhs => rw [(G.labelled.setting W).decompose q (current (G.labelled.setting W) f q),map_sum]
  rw [currentField,points_strip]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul,frame_labels,current_pair,mul_neg]

/-- The components extend smoothly near every point of the strip. -/
theorem currentField_chart (hf : SmoothScalar A f) :
    ChartSmooth (Slab.side W.J.carrier Space) (currentField G W f) := by
  refine ChartSmooth.sum _ fun a _ => ChartSmooth.smul ?_ ?_
  · refine ((ChartSmooth.const (sign a)).mul fun z hz => ?_).neg
    exact scalar_extends (Atoms.smooth_stress (G.labelled.setting W) hf 0 a) (first W) hz.1
  · exact (G.smooth_e a).mono fun z hz => ⟨W.sub hz.1,hz.2⟩

theorem currentField_slab (hf : SmoothScalar A f) :
    Slab.Smooth W.J.carrier (currentField G W f) := fun z hz => by
  obtain ⟨g,D,ho,hzD,hg,he⟩ := currentField_chart (G := G) hf z hz
  exact Slab.germ_iff.mpr ⟨D,g,ho,hzD,hg,he⟩

theorem currentField_smooth (hf : SmoothScalar A f) :
    SmoothVector W.J (currentField G W f) :=
  Optical.Alignment.smoothVector_space (currentField_chart hf).smoothOn

/-- The current vanishes outside of the differential support. -/
theorem currentField_zero {q : W.J × Space} (h : q ∉ differentialSupport A f) :
    currentField G W f (incl q) = 0 := by
  have hd : mvfderiv A f q = 0 := Atoms.derivative_zero h
  have hg : gradient A (G.labelled.metric W) f q = 0 := by
    rw [gradient]
    exact (congrArg _ hd).trans (map_zero _)
  have hT : (G.labelled.setting W).T f q = 0 := DFunLike.congr_fun hd _
  rw [← current_labels,current,hT,hg]
  simp

private theorem divergence_congr {g g' : BilinearField A (W.J × Space)} (h : g = g')
    (hg : SmoothMetric A g) (hg' : SmoothMetric A g') (Y : ∀ q : W.J × Space, TangentSpace A q)
    (q : W.J × Space) : Current.divergence hg Y q = Current.divergence hg' Y q := by
  subst h
  rfl

/-- The divergence of the current in the normal labels, with the derivatives within the strip. -/
theorem currentField_divergence (hf : SmoothScalar A f) (q : W.J × Space) :
    traceL ((strip G W).cov (currentField G W f) (incl q)) = -bulk (G.labelled.setting W) f q := by
  have h := divergence_current (G.labelled.setting W) q hf
  rw [← divergence_congr (strip_field G W) (strip G W).lorentzian.toSmoothMetric] at h
  refine Eq.trans ?_ h
  let L : (ℝ × Space) →L[ℝ] ℝ × Space := (strip G W).lorentzian.toSmoothMetric.vectorDerivative
    (current (G.labelled.setting W) f) q
  have ht : traceL L = traceL ((strip G W).cov (currentField G W f) (incl q)) :=
    traceL_eq_of_intertwines (L := (dι q : (ℝ × Space) →L[ℝ] ℝ × Space)) (incl_invertible q)
      (SlabMetric.connection (P := strip G W) (currentField_slab hf) (current_labels f) q)
  exact ht.symm

/-- The divergence in the subslab of the normal product. -/
theorem subslab_divergence (hf : SmoothScalar A f) (hs : W.J.carrier ⊆ G.times.carrier)
    (q : W.J × Space) :
    (G.product.subslab hs).currentDivergence (currentField G W f) (incl q) =
      -bulk (G.labelled.setting W) f q := by
  refine Eq.trans (congrArg traceL (ContinuousLinearMap.ext fun X => ?_))
    (currentField_divergence hf q)
  exact NormalSlab.cov_space _ _ _

end Curvature.Strategy.Provisional.WaveFlux
