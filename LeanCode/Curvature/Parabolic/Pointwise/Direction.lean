import Curvature.Parabolic.Pointwise.Evaluation

/-!
# Closure under directional derivatives

Combine one parameter derivative, one time derivative and the two
spatial derivatives by constant coefficients. This gives another
family with all required Sobolev orders.
-/

open Set Filter MeasureTheory
open scoped Real Topology ContDiff BoundedContinuousFunction
noncomputable section

namespace Curvature.Parabolic.Pointwise
open Sobolev (Domain Hs axis directional)
open CurveIntegral (extend)

set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {hab : a < b} {P : Set E}

namespace Family
variable (F : Family hab P) {p : E} {t : ℝ}


def plus (G : Family hab P) : Family hab P where
  open_set := F.open_set
  V l j p := F.V l j p + G.V l j p
  smooth l j := (F.smooth l j).add (G.smooth l j)
  common l i j h p hp t := by
    change orderMap h (F.V l j p t + G.V l j p t) = F.V l i p t + G.V l i p t
    rw [map_add,F.common l i j h p hp t,G.common l i j h p hp t]
  deriv l j p hp t := (F.deriv l j p hp t).add (G.deriv l j p hp t)

def scale (c : ℝ) : Family hab P where
  open_set := F.open_set
  V l j p := c • F.V l j p
  smooth l j := (F.smooth l j).const_smul c
  common l i j h p hp t := by
    change orderMap h (c • F.V l j p t) = c • F.V l i p t
    rw [map_smul,F.common l i j h p hp t]
  deriv l j p hp t := (F.deriv l j p hp t).const_smul c

theorem plus_value (G : Family hab P) (z : Point E) :
    (F.plus G).value z = F.value z + G.value z :=
  (probe z.2.2).map_add (F.sectionAt 0 2 z.1 z.2.1) (G.sectionAt 0 2 z.1 z.2.1)

theorem scale_value (c : ℝ) (z : Point E) :
    (F.scale c).value z = c • F.value z :=
  map_smul (probe z.2.2) c (F.sectionAt 0 2 z.1 z.2.1)

def direction (v : Point E) : Family hab P :=
  (F.param v.1).plus ((F.next.scale v.2.1).plus
    (((F.spatial 0).scale (v.2.2 0)).plus ((F.spatial 1).scale (v.2.2 1))))

def timePart (z : Point E) : ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (F.next.value z)

def fibrePart (z : Point E) : ℝ × Plane →L[ℝ] ℝ :=
  (F.timePart z).coprod (F.spatialPart z)

def full (z : Point E) : Point E →L[ℝ] ℝ :=
  (F.paramPart z).coprod (F.fibrePart z)

theorem full_apply {z : Point E} (hz : z ∈ strip a b P) (v : Point E) :
    F.full z v = (F.direction v).value z := by
  obtain ⟨p,t,y⟩ := z
  change p ∈ P ∧ t ∈ Icc a b ∧ y ∈ (univ : Set Plane) at hz
  simp only [direction,plus_value,scale_value,full,fibrePart,timePart,
    ContinuousLinearMap.coprod_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply,F.paramPart_apply hz.1,F.spatialPart_apply hz.1,Fin.sum_univ_two]

variable [FiniteDimensional ℝ E]

theorem full_regularity (n : ℕ) (ih : ∀ G : Family hab P,
    ContDiffOn ℝ n G.value (strip a b P)) :
    ContDiffOn ℝ n F.full (strip a b P) :=
  contDiffOn_clm_apply.mpr fun v =>
    (ih (F.direction v)).congr fun _ hz => F.full_apply hz v

theorem full_continuous : ContinuousOn F.full (strip a b P) :=
  (F.full_regularity 0 (fun G => by simpa only [Nat.cast_zero,contDiffOn_zero]
    using G.value_continuous)).continuousOn

theorem param_continuous : ContinuousOn F.paramPart (strip a b P) := by
  have hc := F.full_continuous.clm_comp
    (continuousOn_const (c := ContinuousLinearMap.inl ℝ E (ℝ × Plane)))
  refine hc.congr fun z _ => ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [full]

theorem fibre_continuous : ContinuousOn F.fibrePart (strip a b P) := by
  have hc := F.full_continuous.clm_comp
    (continuousOn_const (c := ContinuousLinearMap.inr ℝ E (ℝ × Plane)))
  refine hc.congr fun z _ => ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [full]

omit [FiniteDimensional ℝ E] in
theorem space_continuous : ContinuousOn F.spatialPart (strip a b P) := by
  refine contDiffOn_zero.mp (contDiffOn_clm_apply.mpr fun v => ?_)
  rw [contDiffOn_zero]
  have hc := continuousOn_finsetSum Finset.univ
    (f := fun i z => v i • (F.spatial i).value z)
    (fun i _ => (F.spatial i).value_continuous.const_smul (v i))
  exact hc.congr fun z hz => F.spatialPart_apply hz.1 _ _ _

omit [FiniteDimensional ℝ E] in
theorem time_continuous : ContinuousOn F.timePart (strip a b P) :=
  ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)).continuous.comp_continuousOn
    F.next.value_continuous

end Family
end Curvature.Parabolic.Pointwise
