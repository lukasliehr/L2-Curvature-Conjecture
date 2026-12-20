import Curvature.Extension.Classical.Interior.Variation
import Curvature.Extension.Classical.Interior.Read
import Curvature.Extension.Classical.Interior.Map
import Curvature.Extension.Classical.Interior.Bounds
import Curvature.Extension.Classical.Interior.Locality

/-!
# Locality of every multilinear derivative of the constraint map

Apply the local representative theorem to a finite family of variations
through the base point. Restricted source classes agree for every small
parameter, so the derivatives of arbitrary order agree on the same set.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Interior

open Residual
attribute [local instance] correctionReal pairReal sourceReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 700000

variable {z : Correction} {v : X → CorrectionValue} {m : ℕ} {S : Set X}

theorem Represents.zero : Represents 0 0 := by
  constructor
  · exact Residual.on_volume Space.repr_zero
  · exact Residual.on_volume Space.repr_zero

theorem Represents.sum {ι : Type*} (s : Finset ι) {U : ι → Correction}
    {w : ι → X → CorrectionValue} (h : ∀ i, Represents (U i) (w i)) :
    Represents (∑ i ∈ s, U i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Represents.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

theorem Represents.variation {U : Fin m → Correction} {w : Fin m → X → CorrectionValue}
    (h : Represents z v) (hw : ∀ i, Represents (U i) (w i)) (t : Fin m → ℝ) :
    Represents (variation z U t) (variation v w t) :=
  h.add (Represents.sum _ (fun i => (hw i).smul (t i)))

theorem variation_smooth {w : Fin m → X → CorrectionValue}
    (hv : ContDiff ℝ ∞ v) (hw : ∀ i, ContDiff ℝ ∞ (w i)) (t : Fin m → ℝ) :
    ContDiff ℝ ∞ (variation v w t) := by
  refine hv.add ?_
  simp only [show (∑ i, t i • w i) = (fun x => ∑ i, t i • w i x) by
    funext x; simp [Finset.sum_apply]]
  exact ContDiff.sum fun i _ => (contDiff_const (c := t i)).smul (hw i)

theorem variation_eq {w w' : Fin m → X → CorrectionValue}
    (he : ∀ i, w i =ᶠ[𝓝ˢ S] w' i) (v : X → CorrectionValue) (t : Fin m → ℝ) :
    variation v w t =ᶠ[𝓝ˢ S] variation v w' t := by
  filter_upwards [eventually_all.mpr he] with x hx
  simp only [variation,Pi.add_apply, Finset.sum_apply,Pi.smul_apply,hx]

theorem variation_small (hz : ‖z‖ < τ) (U : Fin m → Correction) :
    ∀ᶠ t in 𝓝 0, ‖variation z U t‖ < τ := by
  apply (variation_continuous z U).norm.continuousAt.eventually (gt_mem_nhds _)
  simpa

theorem read_N_eq {z' : Correction} {w : X → CorrectionValue} (hS : MeasurableSet S)
    (hz : ‖z‖ < τ) (hz' : ‖z'‖ < τ)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (hr : Represents z v)
    (hr' : Represents z' w) (he : v =ᶠ[𝓝ˢ S] w) :
    readSource S (N z) = readSource S (N z') := by
  apply Lp.ext
  refine (readSource_ae _ _).trans (EventuallyEq.trans ?_ (readSource_ae _ _).symm)
  filter_upwards [ae_restrict_of_ae (field_ae (local_N hz hv hr)),
    ae_restrict_of_ae (field_ae (local_N hz' hw hr')), ae_restrict_mem hS] with x hx hx' hSx
  exact hx.trans ((nonlinear_congr (he.filter_mono (nhds_le_nhdsSet hSx))).trans hx'.symm)

theorem N_smooth_at (hz : ‖z‖ < τ) : ContDiffAt ℝ ∞ N z :=
  regular_N.smooth.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))

theorem higher_local (hS : MeasurableSet S) (hz : ‖z‖ < τ)
    (hv : ContDiff ℝ ∞ v) (hr : Represents z v)
    {U U' : Fin m → Correction} {w w' : Fin m → X → CorrectionValue}
    (hw : ∀ i, ContDiff ℝ ∞ (w i)) (hw' : ∀ i, ContDiff ℝ ∞ (w' i))
    (hU : ∀ i, Represents (U i) (w i)) (hU' : ∀ i, Represents (U' i) (w' i))
    (he : ∀ i, w i =ᶠ[𝓝ˢ S] w' i) :
    readSource S (iteratedFDeriv ℝ m N z U) = readSource S (iteratedFDeriv ℝ m N z U') := by
  let f := readSource S ∘ N
  have hf : ContDiffAt ℝ ∞ f z := (readSource S).contDiff.contDiffAt.comp z (N_smooth_at hz)
  have heq : f ∘ variation z U =ᶠ[𝓝 0] f ∘ variation z U' := by
    filter_upwards [variation_small hz U,variation_small hz U'] with t ht ht'
    exact read_N_eq hS ht ht' (variation_smooth hv hw t) (variation_smooth hv hw' t)
      (hr.variation hU t) (hr.variation hU' t) (variation_eq he v t)
  have hh := variation_local hf heq
  unfold f at hh
  rw [(readSource S).iteratedFDeriv_comp_left (N_smooth_at hz)
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)] at hh
  exact hh

end Curvature.Extension.Classical.Interior
