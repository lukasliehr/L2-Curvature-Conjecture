import Curvature.Optical.Bootstrap.GraphSource.Factors

/-!
# Quadratic cost of a scalar entry of the Bianchi error

The fixed constants are independent of the face and of the length
of the time interval. The parameter is never divided out. Each
summand below carries the lapse in the curvature factor.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphSource

open Sharp (X Cutoff time slab)
open Sharp.Frame (ListSpace basis)
open Massive (W₁ Covector ScalarPair)
open Sobolev (L2Class Hs)
open Sobolev.VectorDistribution (complexInjection L1Loc Test)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s t : ℝ} (A : SmallFace C p K₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

variable {V E : Type*} [NormedAddCommGroup V] [NormedAddCommGroup E]
    {f g : PlaneEvent → V} {a b : ℝ}

def Quadratic (s η : ℝ) (f : PlaneEvent → V) (a : ℝ) :=
  Remainder s f (ENNReal.ofReal (a * η^2))

namespace Quadratic

theorem add (h : Quadratic s η f a) (k : Quadratic s η g b) :
    Quadratic s η (fun z => f z + g z) (|a|+|b|) := by
  refine (Remainder.add h k).mono ?_
  rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (le_abs_self a) (sq_nonneg _))) (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self b) (sq_nonneg _)))

theorem scale [NormedSpace ℝ V] (h : Quadratic s η f a) (c : ℝ) :
    Quadratic s η (fun z => c • f z) (‖c‖*a) := by
  unfold Quadratic
  rw [mul_assoc,ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm]
  exact Remainder.smul h _

theorem map [NormedSpace ℝ V] [NormedSpace ℝ E] (h : Quadratic s η f a) (T : V →L[ℝ] E) :
    Quadratic s η (fun z => T (f z)) (‖T‖*a) := by
  unfold Quadratic
  rw [mul_assoc,ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm]
  exact Remainder.map h _

theorem sum {u : Fin 2 → PlaneEvent → V} {B : Fin 2 → ℝ}
    (h : ∀ i, Quadratic s η (u i) (B i)) :
    Quadratic s η (fun z => ∑ i, u i z) (|B 0| + |B 1|) := by
  simp only [Fin.sum_univ_two]
  exact (h 0).add (h 1)

end Quadratic

def mulCost (K₀ L : ℝ) := ‖ContinuousLinearMap.lsmul ℝ (E := ℝ) ℝ‖ *
  (L * (massiveCost K₀ * fluxCost K₀))

def weighted (u v : PlaneEvent → ℝ) (z : PlaneEvent) := A.setting.n z * (u z * v z)

theorem weighted_bound {u v : PlaneEvent → ℝ} {L : ℝ} (hu : Quartic s u (L * η))
    (hv : CurvatureInput s K₀ η v) :
    Quadratic s η (weighted A u v) (mulCost K₀ L) := by
  have hn := A.setting.n_smooth.continuousOn
  have hb : ∀ z ∈ Planar.strip s, ‖A.setting.n z‖ ≤ massiveCost K₀ :=
    fun z hz => Massive.Correction.Bilinear.n_le A.massive hz
  have hh := product_smul (ContinuousLinearMap.lsmul ℝ (E := ℝ) ℝ)
    hu hv.path (CutTrace.slab_measurable hv.smooth.continuousOn) hn hb
  have he := zero_le_one.trans A.input.one
  have h₀ : 0 ≤ massiveCost K₀ := zero_le_one.trans A.massive.one
  have hη := A.positive
  refine hh.mono ((mul_le_mul_right (mul_le_mul_right hv.bulk _) _).trans_eq ?_)
  rw [← ofReal_norm,← ENNReal.ofReal_mul h₀,← ENNReal.ofReal_mul (norm_nonneg _),
    ← ENNReal.ofReal_mul' (by unfold fluxCost; positivity)]
  exact congrArg ENNReal.ofReal (by unfold mulCost; ring)

end Curvature.Optical.Bootstrap.GraphSource
