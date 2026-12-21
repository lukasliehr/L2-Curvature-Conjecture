import Curvature.Initial.ForcedStrip.FirstNormal.Half.Bounds

/-!
# Sums and scalar multiplication of the three Cartesian components

For `st:initial-angular:W-bounds`, apply the same reciprocal multiplier
on each component before summing. The estimates below allow infinite
leaf sizes unless a finite-size hypothesis is indicated.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal.Half
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (form field Mat)
open Continuity (frame length times)
open Low (vectorSize)
open Norms (leafH leafLp stripLp componentsH components magnitude mixedH mixedComponents
  mixedLp timeLp timeMeasure timeSup multiplier stripSup)
open Sobolev (sum_coord_axis axis)
open LapseMultipliers (scalar scalarSlot vector vectorIndex p reciprocal)
open Phase (coordinate)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

open LapseMultipliers (coefficientField)
open VectorTrace (regular_component regular_prod)

variable {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {s : ℝ} {x : Ambient} {V Z : Ambient → Ambient} {f : Ambient → ℝ}
    (H : Datum T CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)
    (hs : s ∈ times 2)

theorem regular_smul (hf : Regular (F.S w) f) (hV : Regular (F.S w) V) :
    Regular (F.S w) (f • V) :=
  (regular_prod hf hV).post (φ := fun z => z.1 • z.2) (by fun_prop)

theorem measurable_sizeV (hV : ContinuousOn V (F.S w)) :
    AEMeasurable (fun s => sizeV F w s V) timeMeasure := by
  simp_rw [← vector_row]
  exact aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
    (Measurable.tensor (vector.continuous.comp_continuousOn hV) (1/2)).measurable

theorem sizeV_add (F : Phase) (w : Sphere) (s : ℝ) (U V : Ambient → Ambient) :
    sizeV F w s (U + V) ≤ sizeV F w s U + sizeV F w s V := by
  unfold sizeV componentsH
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  let f := fun y => (F.pullScalar w (coordinate U i) s y : ℂ)
  let h := fun y => (F.pullScalar w (coordinate V i) s y : ℂ)
  have he : (fun y => (F.pullScalar w (coordinate (U+V) i) s y : ℂ)) =
      (fun y => ∑ j : Fin 2, ![f,h] j y) := by
    funext y
    simp [Fin.sum_univ_two,f,h,Phase.pullScalar,coordinate]
  rw [leafH,he]
  refine (VectorTrace.Time.size_sum ![f,h]).trans_eq ?_
  rw [Fin.sum_univ_two]
  rfl

theorem sizeV_sub (F : Phase) (w : Sphere) (s : ℝ) (U V : Ambient → Ambient) :
    sizeV F w s (U - V) ≤ sizeV F w s U + sizeV F w s V := by
  unfold sizeV componentsH
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  let f := fun y => (F.pullScalar w (coordinate U i) s y : ℂ)
  let h := fun y => (F.pullScalar w (coordinate V i) s y : ℂ)
  have he : (fun y => (F.pullScalar w (coordinate (U-V) i) s y : ℂ)) =
      (fun y => f y - h y) := funext fun _ => Complex.ofReal_sub ..
  rw [leafH,he]
  exact VectorTrace.Time.size_sub f h

include hs in
theorem sizeV_congr (he : EqOn V Z (F.S w)) : sizeV F w s V = sizeV F w s Z := by
  unfold sizeV componentsH leafH
  refine Finset.sum_congr rfl fun i _ => congrArg (Norms.size (1/2)) ?_
  funext y
  simp only [Phase.pullScalar,coordinate,he (F.mem w (z := (s,y)) ⟨hs,trivial⟩)]

include H hs

theorem scalar_smul (hf : Regular (F.S w) f)
    (hc : Leaf.coefficient g F w s (coefficientField f) < ⊤)
    (hV : Regular (F.S w) V) (ht : sizeV F w s V < ⊤) :
    sizeV F w s (f • V) ≤ ENNReal.ofReal CL *
      Leaf.coefficient g F w s (coefficientField f) * sizeV F w s V := by
  unfold sizeV componentsH at *
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  exact VectorTrace.Time.product H hs hf (regular_component hV i) hc
    (ENNReal.sum_lt_top.mp ht i hi)

omit H hs in
theorem reciprocal_pos (hCL : 1 ≤ CL) : 0 < LapseMultipliers.constant CL := by
  have hc := zero_lt_one.trans_le hCL
  unfold LapseMultipliers.constant
  positivity

include hsmall

theorem power_smul {j : ℕ} (hj : j ∈ Icc 1 3) (hV : Regular (F.S w) V) :
    sizeV F w s (reciprocal F g w j • V) ≤
      ENNReal.ofReal (LapseMultipliers.constant CL) * sizeV F w s V := by
  by_cases ht : sizeV F w s V = ⊤
  · rw [ht,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (reciprocal_pos H.ambient.constant)).ne']
    exact le_top
  obtain ⟨A⟩ := LapseMultipliers.action H w hsmall hs hj (by norm_num : |(1:ℝ)/2| ≤ 1/2)
  obtain ⟨Z,hZ⟩ := Leaf.finite_iff.mp (lt_top_iff_ne_top.mpr ht)
  refine le_trans ?_ ((A.components Z).trans_eq (congrArg (_ * ·) hZ.size_eq.symm))
  unfold sizeV componentsH leafH Leaf.rowSize
  refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
  have hz : ContDiff ℝ ∞ (fun y => (F.pullScalar w (coordinate V i) s y : ℂ)) :=
    ((regular_component hV i).post Complex.ofRealCLM.contDiff).smooth.comp_contDiff
      (F.chart w hs).1 (fun _ => F.mem w ⟨hs,trivial⟩)
  have he := (A.smooth hz (hZ i)).size_eq
  exact Eq.trans (congrArg (Norms.size (1/2)) (funext fun _ => Complex.ofReal_mul ..)) he

end Curvature.Initial.ForcedStrip.FirstNormal.Half
