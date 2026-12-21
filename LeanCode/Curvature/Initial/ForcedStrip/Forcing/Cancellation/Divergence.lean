import Curvature.Initial.ForcedStrip.Forcing.Cancellation.Flux
import Curvature.Initial.ForcedStrip.VectorTrace.Mixed.Norm

/-!
# Real divergence estimates on the closed strip

For `st:initial-angular:r-forcing`, apply (P3)(vi) to the Cartesian
components of a smooth real tangent field. The divergence of its
imaginary part is zero. The same proof covers both endpoint orders.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open VectorTrace (covTwo)
open Low (kArray)

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

open Continuity (times)
open Phase (coordinate)
open Norms (leafH leafLp componentsH components mixedH mixedComponents mixedLp timeMeasure)
open VectorTrace (regular_component)
open Low (vectorSize)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {s ρ : ℝ} {V : Ambient → Ambient} (H : Datum τ CL ε g k F) (hs : s ∈ times 2)
    (hV : Regular (F.S w) V) (ht : ∀ x ∈ F.S w, F.du w x (V x) = 0)

private theorem divP_real (F : Phase) (g : Field) (w : Sphere) (V : Ambient → Ambient) :
    Leaf.divergence F g w (Leaf.ofReal (coordinate V)) =
      (fun z => (F.divP g w V z : ℂ)) := by
  have hr : Leaf.vectorPart Complex.re (Leaf.ofReal (coordinate V)) = V := rfl
  have hi : Leaf.vectorPart Complex.im (Leaf.ofReal (coordinate V)) = fun _ => 0 := rfl
  have hz (x : Ambient) : F.divP g w (fun _ => 0) x = 0 := by
    simp [Phase.divP,Phase.vectorD]
  funext x
  rw [Leaf.divergence,hr,hi,hz]
  simp

include H hV

theorem divP_smooth : ContDiffOn ℝ ∞ (F.divP g w V) (F.S w) := by
  have hd := VectorTrace.smooth_vectorDCLM H hV
  have hg := ((H.ambient.joint_form F).restrict w).smooth
  unfold Phase.divP
  refine ContDiffOn.sum fun i _ => ?_
  have hi := VectorTrace.smooth_leafFrame H w i
  exact (hg.clm_apply (hd.clm_apply hi)).clm_apply hi

include ht hs

theorem divergence_order (hρ : ρ ∈ Icc (-1/2:ℝ) (3/2)) :
    leafH F w s (ρ-1) (F.divP g w V) ≤
      ENNReal.ofReal CL * componentsH F w s ρ (coordinate V) := by
  by_cases hfin : componentsH F w s ρ (coordinate V) = ⊤
  · rw [hfin,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le H.ambient.constant)).ne']
    exact le_top
  have hu : Leaf.SmoothRow F w s (Leaf.ofReal (coordinate V)) :=
    fun i => Leaf.smooth_of_regular ((regular_component hV i).post Complex.ofRealCLM.contDiff) s
  have hz : Leaf.Tangent F w s (Leaf.ofReal (coordinate V)) := by
    intro x hx
    exact ⟨ht x hx.1,map_zero _⟩
  have hh := H.calculus.leaf.derivative.divergence_classical w s hs ρ hρ _
    hu hz (lt_top_iff_ne_top.mpr hfin)
  rw [divP_real] at hh
  exact hh

theorem divergence_zero :
    leafH F w s (-1) (F.divP g w V) ≤
      ENNReal.ofReal CL * componentsH F w s 0 (coordinate V) := by
  simpa only [zero_sub] using divergence_order H hs hV ht
    (by norm_num : (0:ℝ) ∈ Icc (-1/2) (3/2))

theorem divergence_negative_half :
    leafH F w s (-3/2) (F.divP g w V) ≤
      ENNReal.ofReal CL * componentsH F w s (-1/2) (coordinate V) := by
  simpa only [show (-1:ℝ)/2 - 1 = -3/2 by norm_num] using divergence_order H hs hV ht
    (by norm_num : (-1:ℝ)/2 ∈ Icc (-1/2) (3/2))

theorem divergence_lower (hρ : ρ ∈ Icc (-1/2:ℝ) (3/2)) :
    leafH F w s (-3/2) (F.divP g w V) ≤
      ENNReal.ofReal CL * componentsH F w s ρ (coordinate V) :=
  (Norms.lower_le (show (-3:ℝ)/2 ≤ ρ-1 by linarith [hρ.1]) _).trans
    (divergence_order H hs hV ht hρ)

omit hs in
theorem divergence_mixed (hρ : ρ ∈ Icc (-1/2:ℝ) (3/2)) :
    mixedH F w 2 (-3/2) (F.divP g w V) ≤
      ENNReal.ofReal CL * mixedComponents F w 2 ρ (coordinate V) := by
  have hd : AEMeasurable (fun s => leafH F w s (-3/2) (F.divP g w V)) timeMeasure :=
    aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
      (Measurable.scalar (divP_smooth H hV).continuousOn _).measurable
  have hv : AEMeasurable (fun s => componentsH F w s ρ (coordinate V)) timeMeasure :=
    Finset.aemeasurable_fun_sum _ fun i _ => Measurable.scalar_ae (regular_component hV i) ρ
  exact Norms.time_le 2 _ hd hv (fun _ hs => divergence_lower H hs hV ht hρ)

end Curvature.Initial.ForcedStrip.Forcing
