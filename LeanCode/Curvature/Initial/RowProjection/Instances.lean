import Curvature.Initial.RowProjection.Trace

/-!
# Projected scalar instances for the rows

Use the logarithmic lapse and either real component of a symbol
remainder. The angular derivative of the remainder has the weak
gradient in (S3) as its actual Cartesian gradient.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal Real ContDiff Topology Manifold Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RowProjection
open Angular (Sphere Space planeAt)
open AngularChain (d)
open CapArea (frame)
open Sobolev (Gradient axis classicalGradient)
open StructuredSymbol (Pair)
open DiagonalCaps (Geometry H1real)
open RowFields (lower upper unit projection axis_le grad_pair)
open ForcedStrip.Low (symbolLength symbols)
open ForcedStrip.VectorTrace.Elliptic (form_le)
open SelectedCartesian (sum3 on_axes)
open Double (Metric Phase)
local notation "J" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open StructuredSymbol (Symbol S3 gradientSize)
open AngularIncrement (angular)

def extract (j : Bool) : ℂ →L[ℝ] ℝ :=
  if j then Complex.imCLM else Complex.reCLM

def part {R : ℝ} (b : Symbol R) (j : Bool) := extract j ∘ b.remainder

def logPhase (P : Pair) (z : Space × Sphere) := P.G.logA z.2 z.1

variable (P : Pair)

theorem log_family : Family P (logPhase P) P.ε := by
  refine ⟨P.ε_pos.le,RowRegular.log_smooth P,fun w => ⟨0,RowRegular.log_exterior P w⟩,
    RowFields.logA P,fun w i => ?_⟩
  have hh : eLpNorm (P.G.gradDLogLength w) 2 P.G.volumeG ≤ ENNReal.ofReal (P.C₁ * P.ε) :=
    le_add_self.trans (le_self_add.trans (le_self_add.trans (P.g4 w)))
  refine (eLpNorm_mono_real (g := P.G.gradDLogLength w) (fun x => ?_)).trans
    (RowFields.convert_norm P (.inl rfl) hh)
  rw [Real.norm_of_nonneg (show 0 ≤ P.G.gradLength _ x from Real.sqrt_nonneg _)]
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j =>
    P.G.gradLength (angular (logPhase P) w (frame w j)) x ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

variable (b : Symbol P.G.R₀) (hb : ContMDiff J 𝓘(ℝ,ℂ) ∞ b.value)

theorem extract_eq (j : Bool) (f : Space → ℂ) : extract j ∘ f = RowFields.part j f := by
  cases j <;> rfl

include hb

theorem angular_part (j : Bool) (w : Sphere) (e : planeAt w) :
    angular (part b j) w e = RowFields.part j (b.dr w e) := by
  rw [← extract_eq]
  funext x
  have hh : ContMDiff (𝓡 2) 𝓘(ℝ,ℂ) ∞ (fun z => b.remainder (x,z)) :=
    (b.remainder_smooth hb).comp (contMDiff_const.prodMk contMDiff_id)
  have he := AngularChain.first_at (extract j).contDiff.contDiffAt (hh w) e
  rw [(extract j).fderiv] at he
  exact he

theorem symbol_family (hS : S3 P.G b P.E) (j : Bool) :
    Family P (part b j) P.E := by
  refine ⟨P.nonneg,(extract j).contDiff.contMDiff.comp (b.remainder_smooth hb),
    fun w => ⟨0,fun x hx => by rw [part,Function.comp_apply,b.zero x w hx.le,map_zero]⟩,
    fun w => ?_,fun w i => ?_⟩
  · have he : slice (part b j) w = RowFields.part j (b.r w) := extract_eq j _
    rw [he]
    exact RowFields.component P hS (j := j) (.inl rfl)
  let A := fun x => √(∑ k, gradientSize P.G.metric (b.dr w (frame w k)) x ^ 2)
  have ha : eLpNorm A 2 P.G.volumeG ≤ ENNReal.ofReal (P.C₁ * P.E) :=
    (RowRegular.symbol_mixed P b hb hS w).trans
      (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left P.nonneg P.C₁_ge))
  rw [angular_part P b hb j w]
  refine (eLpNorm_mono_real (g := A) (fun x => ?_)).trans (RowFields.convert_norm P (.inl rfl) ha)
  rw [Real.norm_of_nonneg (show 0 ≤ P.G.gradLength _ x from Real.sqrt_nonneg _)]
  refine (RowFields.part_gradient P j _ _).trans (Real.le_sqrt_of_sq_le ?_)
  exact Finset.single_le_sum (f := fun k => gradientSize P.G.metric (b.dr w (frame w k)) x ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem value_derivative (j : Bool) (w : Sphere) (x v : Space) :
    extract j (fderiv ℝ (fun y => b.value (y,w)) x v) =
      fderiv ℝ (slice (part b j) w) x v := by
  have hc : ContDiff ℝ (∞:ℕ∞ω) (b.r w) :=
    ((b.remainder_smooth hb).comp (contMDiff_id.prodMk contMDiff_const)).contDiff
  have he : (fun y => b.value (y,w)) = fun y => b.background w + b.r w y := rfl
  change _ = fderiv ℝ (extract j ∘ b.r w) x v
  rw [he,fderiv_const_add,((extract j).hasFDerivAt.comp x
    (hc.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

end Curvature.Initial.RowProjection
