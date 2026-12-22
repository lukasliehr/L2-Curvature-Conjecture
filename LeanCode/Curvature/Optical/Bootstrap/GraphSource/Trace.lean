import Curvature.Optical.Bootstrap.Low
import Curvature.Optical.Massive.Flat.Derivative

/-!
# The incoming curvature list at every time

The negative half-order assertion of `st:fd113-1:graph-source` is
independent of any supremum of a curvature L² norm. Assemble the
two scalar test bounds in the covector summand of the first
complex block.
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

def insert (i : Fin 2) : ℂ →L[ℂ] W₁ :=
  ContinuousLinearMap.toSpanSingleton ℂ
    (WithLp.toLp 2 (0,EuclideanSpace.single i 1) : W₁)

def incoming (z : PlaneEvent) : W₁ :=
  ∑ i, insert i (CutTrace.betaBar A.setting i z)

def datum (z : PlaneEvent) : W₁ :=
  WithLp.toLp 2 (WithLp.toLp 2 ![(A.setting.n z * A.setting.ρ z : ℝ),
    (A.setting.n z * CutTrace.sigma A.setting z : ℝ)],0)

theorem incoming_eq (z : PlaneEvent) :
    incoming A z = WithLp.toLp 2
      (0,WithLp.toLp 2 fun i => (CutTrace.betaBar A.setting i z : ℂ)) := by
  rw [incoming,Fin.sum_univ_two]
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · simp [insert]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [insert]

theorem entry (ht : t ∈ Icc 0 s) (i : Fin 2) :
    CutTrace.Weak (-(1/2)) (fun x => CutTrace.betaBar A.setting i (t,x))
      (CutTrace.betaCost (traceCost K₀) * η) :=
  A.assumptions.betaBar_bound (CutTrace.rows A.setting) ht i

theorem continuous (ht : t ∈ Icc 0 s) : Continuous (fun x => incoming A (t,x)) :=
  continuous_finsetSum _ fun i _ =>
    (insert i).continuous.comp (Complex.continuous_ofReal.comp (entry A ht i).continuous)

def traceCost₁ (K₀ : ℝ) :=
  (‖insert 0‖ + ‖insert 1‖) * CutTrace.betaCost (traceCost K₀)

theorem trace (ht : t ∈ Icc 0 s) :
    ∃ v : Hs (-(1/2)) 2 W₁, ‖v‖ ≤ traceCost₁ K₀ * η ∧
      complexInjection (-(1/2)) v =
        L1Loc.injection (L1Loc.ofFunction ℂ (continuous A ht).locallyIntegrable) := by
  choose u hu hn using fun i => (entry A ht i).represents
  let w := fun i => Massive.Flat.matrix (-(1/2)) (insert i) (u i)
  have he (i : Fin 2) : ‖w i‖ ≤ ‖insert i‖ * (CutTrace.betaCost (traceCost K₀) * η) :=
    (Massive.Flat.matrix_bound (insert i) (u i)).trans
      (mul_le_mul_of_nonneg_left (hn i) (norm_nonneg _))
  refine ⟨∑ i, w i,?_,Subtype.ext (funext fun φ => ?_)⟩
  · rw [Fin.sum_univ_two]
    exact (norm_add_le _ _).trans ((add_le_add (he 0) (he 1)).trans_eq (by
      unfold traceCost₁
      ring))
  have hi (i : Fin 2) := CutTrace.integrable_test (entry A ht i).continuous φ
  have hc (i : Fin 2) : (complexInjection (-(1/2)) (w i)).val φ =
      ∫ x, φ x • insert i (CutTrace.betaBar A.setting i (t,x)) := by
    dsimp only [w]
    rw [Massive.Flat.matrix_test,
      Sobolev.VectorDistribution.complexInjection_apply,(hu i).action,
      ← (insert i).integral_comp_comm (hi i)]
    exact integral_congr_ae (.of_forall fun x => map_smul (insert i) _ _)
  have hm (i : Fin 2) : Integrable (fun x => φ x • insert i
      (CutTrace.betaBar A.setting i (t,x))) :=
    ((insert i).integrable_comp (hi i)).congr (.of_forall fun x => map_smul (insert i) _ _)
  rw [Fin.sum_univ_two,map_add,Submodule.coe_add,Pi.add_apply,hc,hc,
    L1Loc.injection_ofFunction,← integral_add (hm 0) (hm 1)]
  apply integral_congr_ae
  filter_upwards with x
  change φ x • insert 0 _ + φ x • insert 1 _ = φ x • incoming A (t,x)
  rw [incoming,Fin.sum_univ_two,smul_add]

end Curvature.Optical.Bootstrap.GraphSource
