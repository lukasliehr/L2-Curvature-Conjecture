import Curvature.Optical.Massive.Slice.Morrey.Weak
import Curvature.Sharp.Setting.Slices.Graph
import Curvature.Initial.EntireGraph.Basic

/-!
# Multiplication by a bounded cutoff at order one

For `st:a16-massive:slice`, the product rule applies to the actual
weak gradient. The first-order bound depends on the uniform gradient
bound of the cutoff and is independent of its position.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Slice.Morrey

open Sharp (X)
open Sobolev (L2Class Hs Gradient axis classicalGradient HasWeakGradient)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {W : Type*} [NormedAddCommGroup W] {L : ℝ} {θ : X → ℝ}

theorem bounded_lp {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {f : X → W} {g : X → E} (hf : AEStronglyMeasurable f volume) (hg : MemLp g p volume)
    (hl : 0 ≤ L) (he : ∀ᵐ x ∂volume, ‖f x‖ ≤ L * ‖g x‖) :
    MemLp f p volume ∧ lpNorm f p volume ≤ L * lpNorm g p volume := by
  have hh := eLpNorm_le_mul_eLpNorm_of_ae_le_mul he p
  have ht := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := L)) hg.2
  refine ⟨⟨hf,hh.trans_lt ht⟩,?_⟩
  rw [← toReal_eLpNorm hf,← toReal_eLpNorm hg.1]
  exact (ENNReal.toReal_mono ht.ne hh).trans_eq (by
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hl])

theorem lp_two (u : L2Class 2 W) : lpNorm u 2 volume = ‖u‖ :=
  (toReal_eLpNorm (Lp.aestronglyMeasurable u)).symm.trans (Lp.norm_def u).symm

variable [InnerProductSpace ℂ W] [r : NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [CompleteSpace W]

omit [InnerProductSpace ℂ W] [IsScalarTower ℝ ℂ W] [CompleteSpace W] in
theorem cutoff_term (x : X) (w : W) :
    ‖(WithLp.toLp 2 (fun i => fderiv ℝ θ x (axis i) • w) : Gradient 2 W)‖ =
      ‖fderiv ℝ θ x‖ * ‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← Initial.EntireGraph.norm_gradient,PiLp.norm_sq_eq_of_L2,mul_pow,
    PiLp.norm_sq_eq_of_L2,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    change ‖fderiv ℝ θ x (axis i) • w‖^2 = _
    rw [norm_smul,mul_pow]
    rfl

theorem weak_gradient (F : Hs 1 2 W) :
    ∃ g : L2Class 2 (Gradient 2 W), HasWeakGradient ⊤ (value zero_le_one F) g ∧ ‖g‖ ≤ ‖F‖ := by
  have hr : NormedSpace.restrictScalars ℝ ℂ W = r := NormedSpace.restrictScalars_eq ℝ ℂ
  subst r
  obtain ⟨g,hg⟩ := F.exists_gradient
  refine ⟨g,hg,le_of_sq_le_sq ?_ (norm_nonneg F)⟩
  rw [Hs.norm_one_sq hg]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem realize {u : X → W} {g : X → Gradient 2 W} (hu : MemLp u 2 volume)
    (hg : MemLp g 2 volume) (hw : HasWeakGradient ⊤ u g) :
    ∃ F : Hs 1 2 W, ⇑(value zero_le_one F) =ᵐ[volume] u ∧
      ‖F‖ ≤ lpNorm u 2 volume + lpNorm g 2 volume := by
  have hr : NormedSpace.restrictScalars ℝ ℂ W = r := NormedSpace.restrictScalars_eq ℝ ℂ
  subst r
  let z : Sharp.SlabGraph.graph W :=
    ⟨(hu.toLp _,hg.toLp _),Sharp.SlabGraph.congr hw hu.coeFn_toLp.symm hg.coeFn_toLp.symm⟩
  obtain ⟨F,hF⟩ := Sharp.SlabGraph.member z
  have he : Hs.physical zero_le_one F = hu.toLp _ := hF
  have he' : ⇑(Hs.physical zero_le_one F) =ᵐ[volume] u := by rw [he]; exact hu.coeFn_toLp
  have hh : HasWeakGradient ⊤ (Hs.physical zero_le_one F) (hg.toLp _) :=
    Sharp.SlabGraph.congr hw he'.symm hg.coeFn_toLp.symm
  refine ⟨F,he',le_of_sq_le_sq ?_ (add_nonneg lpNorm_nonneg lpNorm_nonneg)⟩
  rw [Hs.norm_one_sq hh,he,Lp.norm_toLp,Lp.norm_toLp,toReal_eLpNorm hu.1,toReal_eLpNorm hg.1]
  nlinarith only [mul_nonneg (show 0 ≤ lpNorm u 2 volume from lpNorm_nonneg)
    (show 0 ≤ lpNorm g 2 volume from lpNorm_nonneg)]

omit [InnerProductSpace ℂ W] [IsScalarTower ℝ ℂ W] [CompleteSpace W] in
private theorem cutoff_bound (f : L2Class 2 W) (hθ : ContDiff ℝ ∞ θ)
    (hL : ∀ x, ‖fderiv ℝ θ x‖ ≤ L) :
    let b := fun x => (WithLp.toLp 2 (fun i => fderiv ℝ θ x (axis i) • f x) : Gradient 2 W)
    MemLp b 2 volume ∧ lpNorm b 2 volume ≤ L * ‖f‖ := by
  intro b
  have hl := (norm_nonneg _).trans (hL 0)
  have hbm : MemLp b 2 volume := by
    refine memLp_piLp_iff.mpr fun i => ?_
    have hc : Continuous (fun x => fderiv ℝ θ x (axis i)) :=
      (hθ.continuous_fderiv (by simp)).clm_apply continuous_const
    refine (bounded_lp (hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
      (Lp.memLp f) hl (.of_forall fun x => ?_)).1
    rw [Pi.smul_apply',norm_smul]
    exact mul_le_mul_of_nonneg_right
      (((fderiv ℝ θ x).le_opNorm _).trans (by rw [Sobolev.norm_axis,mul_one]; exact hL x))
      (norm_nonneg _)
  have hbn := (bounded_lp hbm.1 (Lp.memLp f) hl (.of_forall fun x => by
    rw [show ‖b x‖ = _ from cutoff_term x (f x) (θ := θ)]
    exact mul_le_mul_of_nonneg_right (hL x) (norm_nonneg _))).2
  rw [lp_two] at hbn
  exact ⟨hbm,hbn⟩

omit [InnerProductSpace ℂ W] [IsScalarTower ℝ ℂ W] [CompleteSpace W] in
theorem cutoff_value (hθ : ContDiff ℝ ∞ θ) (hb : ∀ x, |θ x| ≤ 1) (v : L2Class 2 W) :
    MemLp (θ • ⇑v) 2 volume ∧ lpNorm (θ • ⇑v) 2 volume ≤ ‖v‖ := by
  have hh := bounded_lp (hθ.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable v))
    (Lp.memLp v) zero_le_one (.of_forall fun x => by
      rw [Pi.smul_apply',norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))
  rw [lp_two,one_mul] at hh
  exact hh

theorem cutoff (F : Hs 1 2 W) (hθ : ContDiff ℝ ∞ θ) (hb : ∀ x, |θ x| ≤ 1)
    (hL : ∀ x, ‖fderiv ℝ θ x‖ ≤ L) :
    ∃ u : Hs 1 2 W, ⇑(value zero_le_one u) =ᵐ[volume] (fun x => θ x • value zero_le_one F x) ∧
      ‖u‖ ≤ (2+L)*‖F‖ := by
  obtain ⟨g,hg,hgn⟩ := weak_gradient F
  let f := value zero_le_one F
  let b := fun x => (WithLp.toLp 2 (fun i => fderiv ℝ θ x (axis i) • f x) : Gradient 2 W)
  have hl := (norm_nonneg _).trans (hL 0)
  have hbm : MemLp b 2 volume := (cutoff_bound f hθ hL).1
  have hbn : lpNorm b 2 volume ≤ L * ‖f‖ := (cutoff_bound f hθ hL).2
  have h₀ := cutoff_value hθ hb f
  have h₁ := cutoff_value hθ hb g
  have hw : HasWeakGradient ⊤ (θ • ⇑f) (θ • ⇑g + b) := hg.mul_cutoff hθ.contDiffOn
  obtain ⟨u,hu,hn⟩ := realize h₀.1 (h₁.1.add hbm) hw
  refine ⟨u,hu,hn.trans ?_⟩
  have hF : ‖f‖ ≤ ‖F‖ := Hs.physical_norm_le _ _
  have hx := lpNorm_add_le (g := b) h₁.1 (by norm_num)
  exact (add_le_add (h₀.2.trans hF) (hx.trans (add_le_add (h₁.2.trans hgn)
    (hbn.trans (mul_le_mul_of_nonneg_left hF hl))))).trans_eq (by ring)

end Curvature.Optical.Massive.Slice.Morrey
