import Curvature.Exterior.WaveFormula.Basic

/-!
# Smooth fields through the time faces

For `st:fd094-2:wave-formula`, restrict the angular germ to a
fixed sphere point. The spatial derivatives at the caps are ordinary
derivatives of the whole slice. Their joint regularity comes from the
within-derivative on the full product.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology Real RealInnerProductSpace Matrix.Norms.Frobenius
  Curvature.Optical.Slab
noncomputable section

namespace Curvature.Exterior.WaveFormula

open Angular (Sphere Space ChartPlane)
open Optical.NormalData (Event Model momentum column)
open Optical.Slab (side Smooth)
open Einstein (Mat)
open Sobolev (axis)

variable {Λ R R₀ S t : ℝ} (d : ScaledPhase Λ R R₀ S)

set_option synthInstance.maxSize 3072

local notation "D" => side (Icc 0 S) Space

theorem phase_smooth (w : Sphere) : Smooth (Icc 0 S) (phase d w) := by
  rintro ⟨t,x⟩ ⟨ht,-⟩
  let c := chartAt ChartPlane w
  have hw : w ∈ c.source := mem_chart_source _ _
  have hg : Optical.Slab.Germ (Icc 0 S)
      (fun z : ℝ × Model => d.u (z.1,z.2.1,c.symm z.2.2)) (t,x,c w) :=
    Optical.Slab.product_iff.mp d.smooth_u _ (chart_mem_maximalAtlas x) c
      (chart_mem_maximalAtlas w) t ht x (mem_chart_source _ _) w hw
  let a := fun z : Event => (z.1,z.2,c w)
  have ha : ContDiff ℝ ∞ a := by unfold a; fun_prop
  have h := ScaledPhase.reindex (x := (t,x)) ha (J := Icc 0 S)
    (fun _ hz => ⟨hz.1,mem_univ _⟩) hg
  change Optical.Slab.Germ (Icc 0 S) (fun z : Event => d.u (z.1,z.2,c.symm (c w))) (t,x) at h
  rw [c.left_inv hw] at h
  exact h

theorem unique (hS : 0 < S) : UniqueDiffOn ℝ D :=
  (uniqueDiffOn_Icc hS).prod uniqueDiffOn_univ

theorem spatial_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Event → F} (hS : 0 < S) (hf : ContDiffOn ℝ ∞ f D) :
    ContDiffOn ℝ ∞ (fun z : Event => fderiv ℝ (fun x => f (z.1,x)) z.2) D := by
  have hh := hf.fderivWithin (unique hS) (m := ∞) (by simp)
  refine (hh.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ Space))).congr ?_
  intro z hz
  have hd := (hf.differentiableOn (by simp) _ hz).hasFDerivWithinAt
  have hm : ∀ x : Space, (z.1,x) ∈ D := fun _ => ⟨hz.1,mem_univ _⟩
  exact (hd.comp_hasFDerivAt z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
    (.of_forall hm)).fderiv

theorem momentum_smooth (w : Sphere) :
    ContDiffOn ℝ ∞ (fun z : Event => momentum d.u z.1 z.2 w) D :=
  (InnerProductSpace.toDual ℝ Space).symm.contDiff.comp_contDiffOn
    (spatial_smooth d.time.1 (phase_smooth d w).smooth)

theorem inverse_smooth : ContDiffOn ℝ ∞ (fun z => (d.g z)⁻¹) D :=
  MatrixBounds.smooth_inverse d.smooth_g.smooth fun z hz => (positive d hz.1 z.2).det_pos.ne'

theorem raised_smooth (w : Sphere) :
    ContDiffOn ℝ ∞ (fun z : Event => euclideanOperator (d.g z)⁻¹ (momentum d.u z.1 z.2 w)) D :=
  (Optical.PositiveMaps.operator.contDiff.comp_contDiffOn (inverse_smooth d)).clm_apply
    (momentum_smooth d w)

theorem rate_smooth (w : Sphere) :
    ContDiffOn ℝ ∞ (fun z : Event => (b d z.1 z.2 w)⁻¹) D := by
  simp only [b,Star.β,inv_inv]
  exact ((momentum_smooth d w).inner ℝ (raised_smooth d w)).sqrt fun z hz =>
    (Star.μ_pos (positive d hz.1 z.2).inv (d.nonzero _ hz.1 _ w)).ne'

theorem normal_smooth (w : Sphere) : ContDiffOn ℝ ∞ (fun z : Event => N d z.1 z.2 w) D := by
  have hb : ContDiffOn ℝ ∞ (fun z : Event => ((b d z.1 z.2 w)⁻¹)⁻¹) D :=
    (rate_smooth d w).inv fun z hz => (inv_pos.mpr (b_pos d hz.1 z.2 w)).ne'
  simp only [inv_inv] at hb
  exact hb.neg.smul (raised_smooth d w)

theorem k_smooth : ContDiffOn ℝ ∞ (fun z : Event => k d z.1 z.2) D := by
  have hh := d.smooth_g.smooth.fderivWithin (unique d.time.1) (m := ∞) (by simp)
  have hd : ContDiffOn ℝ ∞ (fun z : Event =>
      derivWithin (fun v => d.g (v,z.2)) (Icc 0 S) z.1) D := by
    refine (hh.clm_apply (contDiffOn_const (c := ((1:ℝ),(0:Space))))).congr ?_
    intro z hz
    have hg := (d.smooth_g.smooth.differentiableOn (by simp) _ hz).hasFDerivWithinAt
    have hm : MapsTo (fun v => (v,z.2)) (Icc 0 S) D := fun _ h => ⟨h,mem_univ _⟩
    exact (hg.comp_hasDerivWithinAt z.1
      (((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)).hasDerivWithinAt)
        hm).derivWithin (uniqueDiffOn_Icc d.time.1 z.1 hz.1)
  exact (((contDiffOn_const (c := (2:ℝ))).mul d.smooth_n.smooth).inv fun z hz =>
    (mul_pos (by norm_num) (lapse_pos d hz.1 z.2)).ne').neg.smul hd

theorem k_slice (ht : t ∈ Icc 0 S) : ContDiff ℝ ∞ (k d t) :=
  contDiffOn_univ.mp ((k_smooth d).comp (contDiffOn_const.prodMk contDiffOn_id)
    fun _ hx => ⟨ht,hx⟩)

end Curvature.Exterior.WaveFormula
