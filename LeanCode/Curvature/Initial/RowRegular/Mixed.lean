import Curvature.Initial.RowRegular.Geometry

/-!
# Classical representatives for the angular symbol gradient

For the smooth symbols of Lemma 62.16, the weak Cartesian gradients
in (S3) are equal almost everywhere to the actual mixed derivatives.
Raising the same spatial slot gives the complex geometric gradient.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RowRegular
open Angular (Sphere Space planeAt)
open StructuredSymbol (Pair Symbol S3 gradientSize mixedSize)
open CapArea (frame)
open Coercivity (radial)
open Sobolev (classicalGradient HasWeakGradient Gradient axis)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2304
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

theorem identify_weak {f : Space → ℂ} {q : Space → Gradient 3 ℂ}
    (hf : ContDiff ℝ ∞ f) (hq : HasWeakGradient ⊤ f q) :
    q =ᵐ[volume] classicalGradient f := by
  have hh : HasWeakGradient ⊤ f (classicalGradient f) :=
    ⟨hf.continuous.locallyIntegrable.locallyIntegrableOn _,fun _ =>
      Sobolev.hasWeakDeriv_of_contDiffOn (hf.of_le (by simp)).contDiffOn _⟩
  simpa using hq.unique hh

theorem differential {f : Space → ℂ} {x : Space} (hf : DifferentiableAt ℝ f x)
    (L : ℂ →L[ℝ] ℝ) :
    (∑ i : Fin 3, L (classicalGradient f x i) • EuclideanSpace.proj i) =
      fderiv ℝ (L ∘ f) x := by
  apply ContinuousLinearMap.ext
  intro v
  rw [(L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  conv_rhs => rw [← Sobolev.sum_coord_axis v,map_sum,map_sum]
  simp only [sum_apply,smul_apply,smul_eq_mul,map_smul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem raised (M : Double.Metric) {f : Space → ℂ} {x : Space}
    (hf : DifferentiableAt ℝ f x) :
    StructuredSymbol.raise M x (classicalGradient f x) =
      ((M.complexGradient f).1 x,(M.complexGradient f).2 x) := by
  unfold StructuredSymbol.raise
  exact Prod.ext (congrArg (M.dot x).inverse (differential hf Complex.reCLM))
    (congrArg (M.dot x).inverse (differential hf Complex.imCLM))

variable (P : Pair)

theorem pointwise (w : Sphere) (x : Space) :
    P.G.a w x ∈ Icc (1/2:ℝ) (3/2) ∧ P.G.daLength w x ≤ P.C₁ * P.ε ∧
      P.G.dNLength w x ≤ P.C₁ :=
  ⟨P.g2.lapse_bounds w x,P.g2.da_bound P.ε_pos.le (zero_le_one.trans P.C₁_ge) w x,
    P.g2.dN_bound (zero_le_one.trans P.C₁_ge) w x⟩

variable (b : Symbol P.G.R₀) (hb : ContMDiff I 𝓘(ℝ,ℂ) ∞ b.value)

include hb

theorem radial_symbol (w : Sphere) (x : Space) :
    ContDiffAt ℝ ∞ (fun p : Space × Space => b.value (p.1,radial p.2)) (x,w.val) :=
  AngularIncrement.smooth_extend hb x w

theorem symbol_dr_smooth (w : Sphere) (e : planeAt w) : ContDiff ℝ ∞ (b.dr w e) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  exact SelectedCartesian.angular_smooth (J := fun z y => b.remainder (y,z))
    (AngularIncrement.smooth_extend (b.remainder_smooth hb) x w) e

theorem symbol_mixed (hS : S3 P.G b P.E) (w : Sphere) :
    eLpNorm (fun x => √(∑ i, gradientSize P.G.metric (b.dr w (frame w i)) x ^ 2)) 2
      P.G.volumeG ≤ ENNReal.ofReal P.E := by
  obtain ⟨q,hq,h⟩ := hS w
  have hs (i : Fin 2) := symbol_dr_smooth P b hb w (frame w i)
  have he : (fun x => √(∑ i, gradientSize P.G.metric (b.dr w (frame w i)) x ^ 2))
      =ᵐ[P.G.volumeG] mixedSize P.G.metric q := by
    rw [P.G.volume_eq]
    apply (Continuity.dV_ac _).ae_le
    filter_upwards [ae_all_iff.mpr (fun i => identify_weak (hs i) (hq i))] with x hx
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
    rw [hx i,raised P.G.metric ((hs i).differentiable (by simp) x)]
    rfl
  rw [eLpNorm_congr_ae he]
  exact le_add_self.trans h

end Curvature.Initial.RowRegular
