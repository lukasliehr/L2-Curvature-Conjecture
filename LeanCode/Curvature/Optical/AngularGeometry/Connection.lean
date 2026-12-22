import Curvature.Optical.AngularGeometry.Rules
import Curvature.Geometry.MetricExtension

/-!
# The connection in a chart and its angular derivative

For `st:fm114-1:angular-product`. The Koszul formula with the differential of the
metric within the slab gives the Levi-Civita coefficients also on an included
cap. They do not depend on the angle, so that differentiating the covariant
derivative gives the two product terms.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Chart (Form Lin)

/-- A nondegenerate symmetric metric of any signature, smooth up to the caps. -/
structure LocalMetric (V Θ : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] extends Patch V Θ where
  g : V → Form V
  smooth_g : ContDiffOn ℝ ∞ g toPatch.K
  symm : ∀ z ∈ toPatch.K, ∀ X Y, g z X Y = g z Y X
  invertible : ∀ z ∈ toPatch.K, (g z).IsInvertible

namespace LocalMetric

variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] (P : LocalMetric V Θ)
    {q : V × Θ} (ϑ : Θ) {Y Z : V × Θ → V} {a : V × Θ → ℝ}

abbrev R : Set (V × Θ) := P.toPatch.R
abbrev Smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : V × Θ → F) : Prop :=
  P.toPatch.Smooth f
abbrev D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : V × Θ → F) (q : V × Θ) :
    V →L[ℝ] F := P.toPatch.D f q

/-- The Christoffel coefficients from the differential within the slab. -/
def Γ (z : V) : Lin V (Lin V V) :=
  (ContinuousLinearMap.compL ℝ V (Lin V ℝ) V (P.g z).inverse).comp
    (Chart.koszul (fderivWithin ℝ P.g P.S z))

/-- The covariant derivative at a fixed angle, as a map of the direction. -/
def cov (Y : V × Θ → V) (q : V × Θ) : V →L[ℝ] V := P.D Y q + (P.Γ q.1).flip (Y q)

theorem cov_apply (Y : V × Θ → V) (q : V × Θ) (X : V) :
    P.cov Y q X = P.D Y q X + P.Γ q.1 X (Y q) := rfl

theorem cov_const (Y X : V) (q : V × Θ) : P.cov (fun _ => Y) q X = P.Γ q.1 X Y := by
  rw [cov_apply,D,Patch.D_const,zero_apply,zero_add]

theorem smooth_metric : P.Smooth (fun q => P.g q.1) := .lift P.smooth_g

theorem smooth_inverse [CompleteSpace V] : ContDiffOn ℝ ∞ (fun z => (P.g z).inverse) P.toPatch.K :=
  fun z hz => (P.invertible z hz).contDiffAt_map_inverse.comp_contDiffWithinAt z (P.smooth_g z hz)

theorem smooth_Γ [CompleteSpace V] : ContDiffOn ℝ ∞ P.Γ P.toPatch.K := by
  have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ P.g P.S) P.toPatch.K := by
    refine (P.smooth_g.fderivWithin P.uniqueK (by simp)).congr fun z hz => ?_
    exact (fderivWithin_inter (P.openU.mem_nhds hz.2)).symm
  let L' : Lin (Lin V (Lin V (Lin V ℝ))) (Lin V (Lin V (Lin V ℝ))) :=
    (ContinuousLinearMap.flipₗᵢ ℝ V V (Lin V ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  let L : Lin (Lin V (Lin V ℝ)) (Lin V (Lin V ℝ)) :=
    (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hf := L'.contDiff.comp_contDiffOn hd
  have hk : ContDiffOn ℝ ∞ (fun y => Chart.koszul (fderivWithin ℝ P.g P.S y)) P.toPatch.K :=
    ((hd.add hf).sub ((contDiffOn_const (c := L)).clm_comp hf)).const_smul (1 / 2 : ℝ)
  exact ((ContinuousLinearMap.compL ℝ V (Lin V ℝ) V).contDiff.comp_contDiffOn
    P.smooth_inverse).clm_comp hk

theorem smooth_cov [CompleteSpace V] (hY : P.Smooth Y) : P.Smooth (P.cov Y) := by
  let L : Lin (Lin V (Lin V V)) (Lin V (Lin V V)) :=
    (ContinuousLinearMap.flipₗᵢ ℝ V V V).toContinuousLinearEquiv.toContinuousLinearMap
  exact hY.D.add ((Patch.Smooth.map L.contDiff (.lift P.smooth_Γ)).apply hY)

variable {P}

theorem lower_eq (hq : q ∈ P.R) (X Y Z : V) :
    P.g q.1 (P.Γ q.1 X Y) Z = (1 / 2 : ℝ) * (fderivWithin ℝ P.g P.S q.1 X Y Z +
      fderivWithin ℝ P.g P.S q.1 Y X Z - fderivWithin ℝ P.g P.S q.1 Z X Y) := by
  change P.g q.1 ((P.g q.1).inverse (Chart.koszul _ X Y)) Z = _
  rw [(P.invertible _ hq.1).self_apply_inverse,Chart.koszul_apply]

theorem dg_symm (hq : q ∈ P.R) (X Y Z : V) :
    fderivWithin ℝ P.g P.S q.1 X Y Z = fderivWithin ℝ P.g P.S q.1 X Z Y := by
  have h (Y Z : V) : P.D (fun q => P.g q.1 Y Z) q X = fderivWithin ℝ P.g P.S q.1 X Y Z := by
    rw [Patch.D_at (P.smooth_metric.at Y) hq,Patch.D_at P.smooth_metric hq]
    rfl
  rw [← h Y Z,← h Z Y]
  exact congrArg (fun A : V →L[ℝ] ℝ => A X)
    (Patch.D_congr (fun w hw => P.symm _ hw.1 Y Z) hq)

theorem injective (hq : q ∈ P.R) {X Y : V} (h : ∀ Z, P.g q.1 X Z = P.g q.1 Y Z) : X = Y :=
  (P.invertible _ hq.1).injective (ContinuousLinearMap.ext h)

theorem Γ_symm (hq : q ∈ P.R) (X Y : V) : P.Γ q.1 X Y = P.Γ q.1 Y X := by
  refine injective hq fun Z => ?_
  rw [lower_eq hq,lower_eq hq,dg_symm hq Z X Y]
  ring

theorem compatible_const (hq : q ∈ P.R) (X Y Z : V) :
    fderivWithin ℝ P.g P.S q.1 X Y Z = P.g q.1 (P.Γ q.1 X Y) Z + P.g q.1 Y (P.Γ q.1 X Z) := by
  rw [P.symm _ hq.1 Y,lower_eq hq,lower_eq hq,dg_symm hq X Z Y,dg_symm hq Y X Z,dg_symm hq Z X Y]
  ring

/-- Metric compatibility for jointly smooth fields. -/
theorem compatible (hY : P.Smooth Y) (hZ : P.Smooth Z) (hq : q ∈ P.R) (X : V) :
    P.D (fun q => P.g q.1 (Y q) (Z q)) q X =
      P.g q.1 (P.cov Y q X) (Z q) + P.g q.1 (Y q) (P.cov Z q X) := by
  rw [Patch.D_apply₂ P.smooth_metric hY hZ hq,cov_apply,cov_apply,map_add,map_add]
  have h := compatible_const hq X (Y q) (Z q)
  change fderivWithin ℝ P.g P.S q.1 X (Y q) (Z q) + _ + _ = _
  rw [h,add_apply]
  ring

/-- The angle does not enter the metric. -/
theorem dot_pair (hY : P.Smooth Y) (hZ : P.Smooth Z) (hq : q ∈ P.R) :
    dot ϑ (fun q => P.g q.1 (Y q) (Z q)) q =
      P.g q.1 (dot ϑ Y q) (Z q) + P.g q.1 (Y q) (dot ϑ Z q) := by
  rw [Patch.dot_apply₂ ϑ P.smooth_metric hY hZ hq,Patch.dot_lift]
  simp

theorem cov_add (hY : P.Smooth Y) (hZ : P.Smooth Z) (hq : q ∈ P.R) :
    P.cov (fun q => Y q + Z q) q = P.cov Y q + P.cov Z q := by
  ext X
  simp only [cov_apply,Patch.D_add hY hZ hq,add_apply,map_add]
  abel

theorem cov_sub (hY : P.Smooth Y) (hZ : P.Smooth Z) (hq : q ∈ P.R) :
    P.cov (fun q => Y q - Z q) q = P.cov Y q - P.cov Z q := by
  ext X
  simp only [cov_apply,Patch.D_sub hY hZ hq,sub_apply,map_sub]
  abel

theorem cov_smul (ha : P.Smooth a) (hY : P.Smooth Y) (hq : q ∈ P.R) (X : V) :
    P.cov (fun q => a q • Y q) q X = P.D a q X • Y q + a q • P.cov Y q X := by
  simp only [cov_apply,Patch.D_smul ha hY hq,map_smul,smul_add]
  abel

theorem cov_congr (h : EqOn Y Z P.R) (hq : q ∈ P.R) : P.cov Y q = P.cov Z q := by
  rw [cov,cov,D,D,Patch.D_congr h hq,h hq]

/-- Lemma `st:fm114-1:angular-product` in a chart. The angular derivative of the
connection has one term for each of the two varying fields. -/
theorem dot_cov [CompleteSpace V] (hY : P.Smooth Y) {X : V × Θ → V} (hX : P.Smooth X)
    (hq : q ∈ P.R) :
    dot ϑ (fun q => P.cov Y q (X q)) q =
      P.cov Y q (dot ϑ X q) + P.cov (dot ϑ Y) q (X q) := by
  have hG : P.Smooth (fun q => P.Γ q.1) := .lift P.smooth_Γ
  have h := Patch.dot_add ϑ (hY.D.apply hX) (hG.apply₂ hX hY) hq
  change dot ϑ (fun q => P.D Y q (X q) + P.Γ q.1 (X q) (Y q)) q = _
  rw [h,Patch.dot_along ϑ hY hX hq,Patch.dot_apply₂ ϑ hG hX hY hq,Patch.dot_lift,cov_apply,
    cov_apply]
  simp only [zero_apply,zero_add]
  abel

end LocalMetric
end Curvature.Optical.AngularGeometry
