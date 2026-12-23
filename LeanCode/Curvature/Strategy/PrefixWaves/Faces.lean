import Curvature.Optical.PhaseSlab.AngularObjects
import Curvature.Strategy.PrefixWaves.Sections

/-!
# The sections of the faces of a prefix

For `st:fd152-2:wave-norms`. At a fixed time a face chart of comparison K becomes a chart of the
slice whose first coordinate is `-v_σ`, by a reflection of this coordinate. Its pulled-back metric
lies between `K⁻¹I` and `KI`. The section `{-v_σ = c}` is the plane at level c in this chart. The
angular charts of a prefix have comparison two, so the section bound holds with the constant 32 for
all functions with values in a Euclidean space, on every section and at both caps.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.PrefixWaves

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Bel.Phase (split)
open Initial.Annulus (CutoffInput Parameters)
open Optical.Lapse (derivativeLength)
open Optical.NormalizedPhase.Interval
open Parabolic (spatialDeriv)
open Provisional
open Restart.Completed (length)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "S₃" => 𝓘(ℝ,Space)
local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S d K : ℝ} (G : Geometry S d) {σ : Sign} {θ : Sphere}

/-- The increasing slice chart of a face chart. Its first coordinate is `-v_σ`. -/
theorem exists_chart (C : FaceChart G.transported σ θ) (hC : C.Comparison K)
    (r : G.labelled.full.J) : ∃ e : Space ≃ₘ^∞⟮S₃,S₃⟯ Space,
      (∀ (c : ℝ) (x : Space), G.labelled.w G.labelled.full σ θ (r,e x) = c ↔ x 0 = c) ∧
      ∀ x, SpatialCap.Comparable K
        (inducedField S₃ S₃ e (G.labelled.g (G.labelled.time G.labelled.full r)) x) := by
  obtain ⟨e₀,he⟩ := C.increasing_slice r.property
  let L : FaceLabels ≃L[ℝ] FaceLabels :=
    (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ R₂)
  let Q : Space ≃L[ℝ] FaceLabels := split.symm.trans L
  let Y : FaceLabels → Space := fun q => C.X (r.val,q)
  have hY : Y = e₀ ∘ L := funext fun q =>
    ((he (L q)).trans (congrArg Y (Prod.ext (neg_neg q.1) rfl))).symm
  have hy : Differentiable ℝ Y := by
    rw [hY]
    exact (e₀.contDiff.differentiable (by simp)).comp L.differentiable
  have hQ (x : Space) : e₀ (split.symm x) = Y (Q x) := he (split.symm x)
  have hz (x : Space) : (split.symm x).1 = x 0 := by
    obtain ⟨z,rfl⟩ := split.surjective x
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (Fin.insertNth_apply_same (α := fun _ => ℝ) 0 z.1 z.2.ofLp).symm
  refine ⟨split.symm.toDiffeomorph.trans e₀,fun c x => ?_,fun x v => ?_⟩
  · have h : G.labelled.w G.labelled.full σ θ (r,e₀ (split.symm x)) = x 0 := by
      rw [hQ]
      refine (neg_mul _ _).trans ?_
      exact (congrArg Neg.neg (C.level r.val r.property (Q x))).trans ((neg_neg _).trans (hz x))
    exact (congrArg (· = c) h).to_iff
  · have hd : mfderiv S₃ S₃ (split.symm.toDiffeomorph.trans e₀) x v =
        spatialDeriv C.X (r.val,Q x) (Q v) := by
      have hf : (split.symm.toDiffeomorph.trans e₀ : Space → Space) = Y ∘ Q := funext hQ
      rw [mfderiv_eq_fderiv,hf,fderiv_comp x (hy _) Q.differentiableAt,Q.fderiv]
      rfl
    have hn : (Q v).1 ^ 2 + ‖(Q v).2‖ ^ 2 = ‖v‖ ^ 2 := by
      obtain ⟨z,rfl⟩ := split.surjective v
      have hq : Q (split z) = L z := congrArg L (split.symm_apply_apply z)
      rw [hq,Optical.Lapse.Data.norm_split_sq]
      exact congrArg (· + ‖z.2‖ ^ 2) (neg_sq z.1)
    have H := hC r.val r.property (Q x) (Q v)
    rw [hn,C.metric_apply] at H
    have hm : inducedField S₃ S₃ (split.symm.toDiffeomorph.trans e₀)
        (G.labelled.g (G.labelled.time G.labelled.full r)) x v v =
          G.transported.slab.slice (r.val,C.X (r.val,Q x)) (spatialDeriv C.X (r.val,Q x) (Q v))
            (spatialDeriv C.X (r.val,Q x) (Q v)) := by
      rw [inducedField_apply,hd]
      refine (labelled_form G r _ _ _).trans ?_
      exact congrArg (fun y : Space => G.g (r.val,y) (spatialDeriv C.X (r.val,Q x) (Q v))
        (spatialDeriv C.X (r.val,Q x) (Q v))) (hQ x)
    exact ⟨H.1.trans_eq hm.symm,hm.trans_le H.2⟩

variable {G}

/-- The section bound for functions with values in a Euclidean space, for a chart of comparison K.
All integrals use the slice metric and the induced area. -/
theorem face_trace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : FaceChart G.transported σ θ) (hK : 1 ≤ K) (hC : C.Comparison K) (c : ℝ)
    (r : G.labelled.full.J) {f : Space → E} (hf : ContDiff ℝ ∞ f)
    (h₆ : eLpNorm f 6 (G.labelled.μ (G.labelled.time G.labelled.full r)) < ⊤)
    (h₂ : eLpNorm (fun x => length (G.labelled.form G.labelled.full r x) (fderiv ℝ f x)) 2
      (G.labelled.μ (G.labelled.time G.labelled.full r)) < ⊤) :
    eLpNorm f 4 (G.labelled.area G.labelled.full σ θ c r) ^ 4 ≤ ENNReal.ofReal (4 * K ^ 3) *
      eLpNorm f 6 (G.labelled.μ (G.labelled.time G.labelled.full r)) ^ 3 *
        eLpNorm (fun x => length (G.labelled.form G.labelled.full r x) (fderiv ℝ f x)) 2
          (G.labelled.μ (G.labelled.time G.labelled.full r)) := by
  obtain ⟨e,he,hc⟩ := exists_chart G C hC r
  have hl : derivativeLength (G.labelled.riemannian (G.labelled.time G.labelled.full r)) f =
      fun x => length (G.labelled.form G.labelled.full r x) (fderiv ℝ f x) :=
    funext (derivativeLength_form G.labelled G.labelled.full r)
  have hm : AEStronglyMeasurable
      (fun x => length (G.labelled.form G.labelled.full r x) (fderiv ℝ f x))
        (G.labelled.μ (G.labelled.time G.labelled.full r)) :=
    ProductSlab.length_measurable (G.labelled.form_metric G.labelled.full r)
      (hf.continuous_fderiv (by simp)).aestronglyMeasurable
  rw [← hl] at hm h₂ ⊢
  exact section_trace G.labelled G.labelled.full r e (he c) hK hc (hf.of_le (by simp)) h₆ ⟨hm,h₂⟩

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {z : Sizes} {K₀ : ℝ}

/-- The section bound on a prefix with angular charts, for functions with values in a Euclidean
space and on every section, including the sections of both caps. -/
theorem prefix_trace {I : Inputs P D hs S d z} (R : AngularRecord I K₀) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (σ : Sign) (θ : Sphere) (c : ℝ)
    (r : I.labelled.full.J) {f : Space → E} (hf : ContDiff ℝ ∞ f)
    (h₆ : eLpNorm f 6 (I.labelled.μ (I.labelled.time I.labelled.full r)) < ⊤)
    (h₂ : eLpNorm (fun x => length (I.labelled.form I.labelled.full r x) (fderiv ℝ f x)) 2
      (I.labelled.μ (I.labelled.time I.labelled.full r)) < ⊤) :
    eLpNorm f 4 (I.labelled.area I.labelled.full σ θ c r) ^ 4 ≤ ENNReal.ofReal 32 *
      eLpNorm f 6 (I.labelled.μ (I.labelled.time I.labelled.full r)) ^ 3 *
        eLpNorm (fun x => length (I.labelled.form I.labelled.full r x) (fderiv ℝ f x)) 2
          (I.labelled.μ (I.labelled.time I.labelled.full r)) := by
  have h := face_trace (R.chart σ (Optical.PhaseSlab.planeBasis θ)) one_le_two
    (R.chart_comparison σ _) c r hf h₆ h₂
  rwa [show (4:ℝ) * 2 ^ 3 = 32 by norm_num] at h

end Curvature.Strategy.PrefixWaves
