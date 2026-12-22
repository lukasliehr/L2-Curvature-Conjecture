import Curvature.Optical.Planar.Energy
import Curvature.Optical.Planar.Bands
import Curvature.Optical.Hodge.Sections

/-!
# Norms and Littlewood–Paley operators on the planar slab

Definition 71.5 (`st:planar:norms`). Use the metric length for the
mixed norms in either order. The closed-interval product measure is
the restriction of the slab measure, with the same null sets after
completion. The fixed-leaf comparison permits infinite norms.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Planar.Geometry

open Sharp (X slab xt)
open Sharp.Frame (SlabField Basis₂ Slab Smooth frameLength densityBound basis Word components
  components_apply components_append words Spatial.array TimeConnection)
open Sharp.Frame.SlabField (vector coordinate)
open Tensor (transition transition_id transition_comp transition_inv frameMatrix)
open Heat.Plane (Comparable)

variable {K T t : ℝ} (A : Geometry K T) {p q : ℕ}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open Sharp.Interface (Field Borel Lebesgue dt)
open Heat.Parameter (Time)

def leaves (t : Time T) := A.leaf t t.property

theorem joint : Sharp.Interface.Joint A.leaves := by
  let f := fun z : Time T × X => (z.1.val,z.2)
  have hc : Continuous f := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hm : MapsTo f univ (strip T) := fun z _ => ⟨z.1.property,trivial⟩
  exact ⟨continuousOn_univ.mp (A.metric.continuousOn.comp hc.continuousOn hm),
    fun i => continuousOn_univ.mp ((A.smooth i).continuousOn.comp hc.continuousOn hm)⟩

theorem field_lengths {F : Field T p q} (hf : Borel F) (a b : ℝ≥0∞) :
    let u := Sharp.Interface.entries A.leaves F
    Measurable (fun t => eLpNorm (fun x => ‖u (t,x)‖) b volume) ∧
    Measurable (fun x => eLpNorm (fun t => ‖u (t,x)‖) a (dt T)) := by
  have hm := (A.joint.measurable_entries hf).norm.stronglyMeasurable
  exact ⟨Sharp.measurable_inner volume hm b,
    Sharp.measurable_inner (dt T) (hm.comp_measurable measurable_swap) a⟩

theorem representative {F : Field T p q} (hf : Lebesgue F) :
    ∃ G : Field T p q, Borel G ∧ F =ᵐ[Sharp.Interface.measure T] G ∧
      ∀ a b : ℝ≥0∞, let u := Sharp.Interface.entries A.leaves G
        Measurable (fun t => eLpNorm (fun x => ‖u (t,x)‖) b volume) ∧
        Measurable (fun x => eLpNorm (fun t => ‖u (t,x)‖) a (dt T)) := by
  obtain ⟨G,hg,he⟩ := Sharp.Interface.borel_version hf
  exact ⟨G,hg,he,A.field_lengths hg⟩

theorem area_bounds {V : Type*} [NormedAddCommGroup V] (f : X → V) (t : ℝ) (a : ℝ≥0∞) :
    ENNReal.ofReal (K ^ (-(1/a.toReal))) * eLpNorm f a volume ≤ eLpNorm f a (A.P t).μ ∧
    eLpNorm f a (A.P t).μ ≤ ENNReal.ofReal (K ^ (1/a.toReal)) * eLpNorm f a volume := by
  obtain ⟨h₁,h₂⟩ := Sharp.Frame.leaf_norm (A.P t) f a
  have hp := Real.rpow_pos_of_pos (A.P t).pos (1/a.toReal)
  refine ⟨?_,h₁⟩
  rw [Real.rpow_neg (A.P t).pos.le,ENNReal.ofReal_inv_of_pos hp]
  exact (mul_le_mul_right h₂ _).trans_eq (by
    rw [← mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top,one_mul])

def mixed (a b : ℝ≥0∞) (F : SlabField p q) := xt T a b (A.magnitude F)
def reverse (a b : ℝ≥0∞) (F : SlabField p q) := Sharp.tx T a b (A.magnitude F)
def Q (F : SlabField p q) := Sharp.Q T (A.magnitude F)

theorem mixed_two {F : SlabField p q} (h : AEStronglyMeasurable (A.entries F) (slab T)) :
    A.mixed 2 2 F = A.two F ∧ A.reverse 2 2 F = A.two F :=
  ⟨Sharp.xt_two h.norm,Sharp.tx_two h.norm⟩

theorem mixed_congr {F G : SlabField p q} (he : F =ᵐ[slab T] G) (a b : ℝ≥0∞) :
    A.mixed a b F = A.mixed a b G ∧ A.reverse b a F = A.reverse b a G ∧ A.Q F = A.Q G := by
  have hh : A.magnitude F =ᵐ[slab T] A.magnitude G :=
    he.mono fun z hz => by simp only [magnitude,entries,hz]
  exact ⟨Sharp.xt_congr _ _ hh,Sharp.tx_congr _ _ hh,Sharp.Q_congr hh⟩

end Curvature.Optical.Planar.Geometry
