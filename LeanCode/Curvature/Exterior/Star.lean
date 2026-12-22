import Curvature.Optical.PositiveMaps
import Curvature.Optical.PreparedInitial.Basic

/-!
# Physical and affine unit normals

Definition 70.1 (`st:exterior:star`). The argument of the normalization
maps is the inverse spatial metric. A column is raised with that inverse
and then normalized with the negative sign for the increasing phase.
-/

open Set Metric Manifold
open scoped ContDiff Manifold Real RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.Star

open Angular (Sphere Space)
open Einstein (Mat Sym)
open Optical.PositiveMaps (pack out Φ operator)

def μ (G : Mat 3) (p : Space) := ⟪p,euclideanOperator G p⟫
def β (G : Mat 3) (p : Space) := (√(μ G p))⁻¹
def N (G : Mat 3) (p : Space) := -β G p • euclideanOperator G p

def μStar (G : Mat 3) (w : Sphere) := μ G w.val
def aStar (G : Mat 3) (w : Sphere) := √(μStar G w)
def bStar (G : Mat 3) (w : Sphere) := β G w.val
def NStar (G : Mat 3) (w : Sphere) := N G w.val

theorem aStar_eq (G : Mat 3) (w : Sphere) : aStar G w = (β G w.val)⁻¹ :=
  (inv_inv _).symm

theorem normalization (G : Sym 3) (l : ℝ) (p : Space) :
    Φ (pack G l p) = out (l * √(μ G.val p)) (β G.val p) (N G.val p) (√(μ G.val p)) :=
  rfl

variable {g G : Mat 3} {p : Space}

theorem μ_pos (hG : G.PosDef) (hp : p ≠ 0) : 0 < μ G p := by
  have h := hG.dotProduct_mulVec_pos (show p.ofLp ≠ 0 from
    fun he => hp (congrArg (WithLp.toLp 2) he))
  rw [star_trivial,matrix_form_inner] at h
  exact h

theorem β_pos (hG : G.PosDef) (hp : p ≠ 0) : 0 < β G p :=
  inv_pos.mpr (Real.sqrt_pos.mpr (μ_pos hG hp))

theorem dual (hg : g.PosDef) (p v : Space) :
    ⟪v,euclideanOperator g (N g⁻¹ p)⟫ = -β g⁻¹ p * ⟪v,p⟫ := by
  rw [N,map_smul,← euclideanOperator_mul,Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),euclideanOperator_one,real_inner_smul_right]

theorem unit (hg : g.PosDef) (hp : p ≠ 0) :
    ⟪N g⁻¹ p,euclideanOperator g (N g⁻¹ p)⟫ = 1 := by
  have h := μ_pos hg.inv hp
  rw [dual hg,N,real_inner_smul_left,real_inner_comm,← mul_assoc,neg_mul_neg,← sq,
    β,inv_pow,Real.sq_sqrt h.le]
  exact inv_mul_cancel₀ h.ne'

theorem affine_unit (hg : g.PosDef) (w : Sphere) :
    ⟪NStar g⁻¹ w,euclideanOperator g (NStar g⁻¹ w)⟫ = 1 :=
  unit hg (p := w.val) (by simp [← norm_pos_iff])

/-- Open ambient smoothness allows matrix extensions without symmetry. -/
theorem smooth (h : 0 < μ G p) :
    ContDiffAt ℝ ∞ (fun z : Mat 3 × Space =>
      (μ z.1 z.2,√(μ z.1 z.2),β z.1 z.2,N z.1 z.2)) (G,p) := by
  have hf : ContDiffAt ℝ ∞ (fun z : Mat 3 × Space => euclideanOperator z.1 z.2) (G,p) :=
    (operator.contDiff.contDiffAt.comp _ contDiffAt_fst).clm_apply contDiffAt_snd
  have hm : ContDiffAt ℝ ∞ (fun z : Mat 3 × Space => μ z.1 z.2) (G,p) :=
    contDiffAt_snd.inner ℝ hf
  have ha := hm.sqrt h.ne'
  have hb := ha.inv (Real.sqrt_pos.mpr h).ne'
  exact hm.prodMk (ha.prodMk (hb.prodMk (hb.neg.smul hf)))

theorem smooth_inverse (hg : g.PosDef) (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : Mat 3 × Space =>
      (μ z.1⁻¹ z.2,√(μ z.1⁻¹ z.2),β z.1⁻¹ z.2,N z.1⁻¹ z.2)) (g,p) :=
  (smooth (μ_pos hg.inv hp)).comp (g,p)
    (((HarmonicBackground.inverse_frobenius hg.det_pos.ne').1.comp _ contDiffAt_fst).prodMk
      contDiffAt_snd)

/-- Restriction to the affine covector. For angular derivatives only
the second input varies. -/
theorem smooth_star (hg : g.PosDef) :
    ContMDiff (𝓡 2) 𝓘(ℝ,ℝ × ℝ × ℝ × Space) ∞ (fun w : Sphere =>
      (μStar g⁻¹ w,aStar g⁻¹ w,bStar g⁻¹ w,NStar g⁻¹ w)) := by
  intro w
  have h := smooth (μ_pos hg.inv (p := w.val) (by simp [← norm_pos_iff]))
  have hi : ContDiffAt ℝ ∞ (fun y : Space => (g⁻¹,y)) w.val :=
    contDiffAt_const.prodMk contDiffAt_id
  exact (h.comp w.val hi).contMDiffAt.comp w (contMDiff_coe_sphere w)

end Curvature.Exterior.Star
