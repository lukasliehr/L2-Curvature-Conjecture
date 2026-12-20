import Curvature.Optical.Family
import Curvature.Optical.Volterra
import Curvature.Parabolic.PathSubstitution
import Curvature.Geometry.LocalInverse

/-!
# Initial values as parameters in a Banach space of paths

Step 1 of Lemma 29.13 (`st:fd031-1:initial-derivatives`). The open
neighbourhood of initial values works for the entire compact interval.
-/

open Filter Set
open scoped ContDiff Topology
open Curvature.Parabolic Curvature.CurveIntegral

noncomputable section

namespace Curvature.Optical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {U : Set (ℝ × E)} {k : ℕ∞} {V : ℝ × E → E}

def constantPath (a b : ℝ) : E →L[ℝ] Path a b E :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const (Icc a b)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun x => (ContinuousMap.norm_le _ (by positivity)).mpr fun _ => le_of_eq (one_mul _).symm

/-- The state and velocity paths are both differentiable in the supremum norm. -/
structure PathFamily [CompleteSpace E] (k : ℕ∞) (U : Set (ℝ × E)) (V : ℝ × E → E)
    (q : Icc a b) (W : Set E) (Z B : E → Path a b E) : Prop where
  state : ContDiffOn ℝ k Z W
  velocity : ContDiffOn ℝ k B W
  graph : ∀ x ∈ W, Z x ∈ pathDomain a b U
  field : ∀ x ∈ W, ∀ t : Icc a b, B x t = V (t, Z x t)
  integral : ∀ x ∈ W, Z x = constantPath a b x +
    primitive (q.property.1.trans q.property.2) q (B x)

variable [CompleteSpace E]

/-- Subtract the primitive of the substituted vector field. -/
def pathResidual (q : Icc a b) (V : ℝ × E → E) (w : Path a b E) : Path a b E :=
  w - primitive (q.property.1.trans q.property.2) q (substitute a b V w)

theorem pathResidual_derivative (q : Icc a b) (hU : IsOpen U) (hV : SpatialRegular k U V)
    (hk : 1 ≤ k) {w : Path a b E} (hw : w ∈ pathDomain a b U) :
    fderiv ℝ (pathResidual q V) w =
      (volterraEquiv q (substitute a b (spatialDeriv V) w)).toContinuousLinearMap := by
  have hd := (primitive (q.property.1.trans q.property.2) q).hasFDerivAt.comp w
    (hV.hasFDerivAt_substitute hk hU hw)
  exact ((hasFDerivAt_id w).sub hd).fderiv

theorem pathResidual_solution (q : Icc a b) (hV : ContinuousOn V U)
    {w₀ : ℝ → E} (hw : Solution U V (Icc a b) w₀)
    {w : Path a b E} (he : ∀ t : Icc a b, w t = w₀ t) :
    pathResidual q V w = constantPath a b (w₀ q) := by
  have hab := q.property.1.trans q.property.2
  have hp : w ∈ pathDomain a b U := fun t => by rw [he]; exact hw.graph _ t.property
  have hd (t : Icc a b) : HasDerivWithinAt (extend hab w) (substitute a b V w t) (Icc a b) t := by
    rw [substitute_apply hV hp, he]
    exact (hw.hasDerivWithinAt t t.property).congr
      (fun s hs => (extend_coe hab w ⟨s, hs⟩).trans (he _)) ((extend_coe hab w t).trans (he t))
  apply ContinuousMap.ext
  intro t
  change w t - CurveIntegral.integral hab (substitute a b V w) q t = w₀ q
  rw [← sub_eq_integral hab hd q t, sub_sub_cancel, he]

/-- Solve locally for the paths as functions of the initial value.
The reference trajectory may start at either endpoint or in the interior. -/
theorem initial_paths (q : Icc a b) (hU : IsOpen U) (hV : SpatialRegular k U V)
    (hk : 1 ≤ k) {w₀ : ℝ → E} (hw : Solution U V (Icc a b) w₀) :
    ∃ (W : Set E) (Z B : E → Path a b E), IsOpen W ∧ w₀ q ∈ W ∧
      (∀ t : Icc a b, Z (w₀ q) t = w₀ t) ∧ PathFamily k U V q W Z B := by
  let w : Path a b E := ⟨(Icc a b).restrict w₀, continuousOn_iff_continuous_restrict.mp hw.cont⟩
  have hw' : w ∈ pathDomain a b U := fun t => hw.graph t t.property
  have hc : ContDiffOn ℝ k (pathResidual q V) (pathDomain a b U) :=
    contDiffOn_id.sub ((primitive (E := E) (q.property.1.trans q.property.2) q).contDiff.comp_contDiffOn
      (hV.contDiffOn_substitute hU a b))
  have he := pathResidual_solution q hV.cont hw (w := w) fun _ => rfl
  obtain ⟨e, heq, hwe, hsub, _, hinv⟩ := smoothLocalInverse
    (isOpen_pathDomain a b hU) hw' hc (by exact_mod_cast hk) (pathResidual_derivative q hU hV hk hw')
  let W := (constantPath a b : E → Path a b E) ⁻¹' e.target
  let Z := e.symm ∘ (constantPath a b : E → Path a b E)
  let B := substitute a b V ∘ Z
  have h₀ : e w = constantPath a b (w₀ q) := by rw [heq, he]
  have hZ : ContDiffOn ℝ k Z W :=
    hinv.comp (constantPath (E := E) a b).contDiff.contDiffOn (fun _ hx => hx)
  have hz : MapsTo Z W (pathDomain a b U) := fun _ hx => hsub (e.map_target hx)
  refine ⟨W, Z, B, e.open_target.preimage (constantPath a b).continuous, ?_, ?_,
    hZ, (hV.contDiffOn_substitute hU a b).comp hZ hz, fun x hx => hz hx,
    fun x hx t => substitute_apply hV.cont (hz hx) t, ?_⟩
  · change constantPath a b (w₀ q) ∈ e.target
    rw [← h₀]
    exact e.map_source hwe
  · intro t
    change e.symm (constantPath a b (w₀ q)) t = _
    rw [← h₀, e.left_inv hwe]
    rfl
  · intro x hx
    have H : e (Z x) = constantPath a b x := e.right_inv hx
    rw [heq, pathResidual, sub_eq_iff_eq_add] at H
    exact H

end Curvature.Optical
