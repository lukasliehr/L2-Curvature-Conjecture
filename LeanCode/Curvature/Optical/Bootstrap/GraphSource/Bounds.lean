import Curvature.Optical.Bootstrap.GraphSource.Caps
import Curvature.Optical.Massive.Slice.Negative.Agreement

/-!
# Uniform estimates for the first-block source

Gather the analytic conclusions of `st:fd113-1:graph-source` for
the same lists and one constant. In particular the negative norm
is computed on the actual L² section at every time. No transport
equation is needed for the estimates in this file.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphSource

open Sharp (X Cutoff time slab)
open Sharp.Frame (ListSpace basis)
open Massive (W₁ Covector ScalarPair)
open Sobolev (L2Class Hs)
open Sobolev.VectorDistribution (complexInjection L1Loc Test)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s t : ℝ} (A : SmallFace C p K₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

open FourierTransform
open Fourier.ProductL2 (slice slice_of_ae)
open Massive.Graph (lower_size lower_distribution physical_as physical_ae)
open Sobolev.VectorDistribution (complexInjection_injective)

def negativeSize (t : Time s) :=
  Sharp.hSize (-(1/2)) (𝓕 (slice volume (incoming A) t) : L2Class 2 W₁)

theorem negative_le (t : Time s) :
    negativeSize A t ≤ ENNReal.ofReal (traceCost₁ K₀ * η) := by
  obtain ⟨v,hv,he⟩ := trace A t.property
  obtain ⟨a,_,ha⟩ := incoming_path A
  have ht := (ha t).symm
  have hu : slice volume (incoming A) t = a t := slice_of_ae ht
  have hlo : -(1/2:ℝ) ≤ 0 := by norm_num
  have hw : Hs.lower hlo ((Hs.zeroEquiv 2 W₁).symm (a t)) = v := by
    apply complexInjection_injective
    rw [lower_distribution,he,← physical_as le_rfl]
    apply congrArg L1Loc.injection
    refine L1Loc.ext ((physical_ae _ _).trans ?_)
    rw [Hs.physical_zero,LinearIsometryEquiv.apply_symm_apply]
    exact (ha t).trans (L1Loc.repr_ofFunction ℂ _).symm
  rw [negativeSize,hu,← lower_size hlo,hw,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hv

def size :=
  eLpNorm (incoming A) 2 (slab s) + eLpNorm (datum A) 2 (slab s) +
    (⨆ t, negativeSize A t) +
    (⨆ t : Time s, eLpNorm (fun x => A.setting.list A.setting.K (t,x)) 4 volume) +
    eLpNorm (A.setting.list A.setting.torsionQ) 2 (slab s)

def coefficient (K₀ : ℝ) :=
  |fluxCost K₀| + |2*fluxCost K₀| + |traceCost₁ K₀| +
    |Massive.FaceTraces.Inputs.cost * Low.flat K₀ 2| + |2*torsionCost K₀|

def constant (K₀ : ℝ) := max (coefficient K₀) (errorCost K₀)

theorem linear :
    size A ≤ ENNReal.ofReal (constant K₀ * η) := by
  have hη := A.positive
  have hb (a : ℝ) : ENNReal.ofReal (a*η) ≤ ENNReal.ofReal (|a| * η) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self a) hη.le)
  have ht := (iSup_le (negative_le A)).trans (hb _)
  have hk := iSup_le (K_bound A)
  rw [← mul_assoc] at hk
  refine (add_le_add (add_le_add (add_le_add (add_le_add
    ((incoming_bulk A).trans (hb _)) ((datum_bulk A).trans (hb _)))
    ht) (hk.trans (hb _))) ((Q_bulk A).trans (hb _))).trans ?_
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [← add_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hη.le)

theorem estimates :
    ClassicalPath (s := s) (incoming A) ∧ ClassicalPath (s := s) (datum A) ∧
    ClassicalPath (s := s) (A.setting.list A.setting.torsionQ) ∧
    ContDiffOn ℝ ∞ (error A) (Planar.strip s) ∧
    size A ≤ ENNReal.ofReal (constant K₀ * η) ∧
    Remainder s (error A) (ENNReal.ofReal (constant K₀ * η^2)) :=
  ⟨incoming_path A,datum_path A,Q_path A,error_smooth A,linear A,
    (error_bound A).mono (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))⟩

end Curvature.Optical.Bootstrap.GraphSource
