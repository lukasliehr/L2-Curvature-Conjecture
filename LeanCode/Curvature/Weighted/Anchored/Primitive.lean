import Curvature.Weighted.Anchored.Curl
import Curvature.Analysis.ConvexPrimitive
import Curvature.Harmonic.Finish.Energy.Divergence

/-!
# Smooth curl-free representatives and their primitives

The first partials of the smooth representative agree almost
everywhere with the weak partials. Continuity removes the exceptional
set before applying the primitive theorem to its associated one-form.

See `st:fd204-1:anchored-correction`.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Distributions RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Anchored

open Sobolev (axis HasWeakDeriv)
open Extension.Ball.Density (D₁)

variable {U W : X → X}

theorem classical_curl (hU : MemA U) (hc : CurlFree U) (hW : ContDiff ℝ ∞ W)
    (he : W =ᵐ[volume] U) (i j : Fin 3) (x : X) :
    fderiv ℝ W x (axis i) j = fderiv ℝ W x (axis j) i := by
  have he' : W =ᵐ[vol ⊤] U := by rwa [vol_top]
  have hw (i) : HasWeakDeriv volume ⊤ [axis i] W (fun y => fderiv ℝ W y (axis i)) :=
    Sobolev.hasWeakDeriv_of_contDiffOn (hW.of_le (by simp)).contDiffOn _
  have hh (i) : (fun y => fderiv ℝ W y (axis i)) =ᵐ[volume] fun y => gradient ⊤ U y i := by
    rw [← vol_top]
    exact (hw i).eq_of_source (hU.1.first_weak i) he'
  have eq : (fun y => fderiv ℝ W y (axis i) j) =ᵐ[volume]
      (fun y => fderiv ℝ W y (axis j) i) := by
    filter_upwards [hh i,hh j,hc i j] with y hi hj h
    rw [hi,hj,h]
  have hd (i j : Fin 3) : Continuous (fun y => fderiv ℝ W y (axis i) j) :=
    (EuclideanSpace.proj j : X →L[ℝ] ℝ).continuous.comp
      ((hW.continuous_fderiv (by simp)).clm_apply continuous_const)
  exact congrFun (Measure.eq_of_ae_eq eq (hd i j) (hd j i)) x

theorem primitive (hW : ContDiff ℝ ∞ W)
    (hc : ∀ i j x, fderiv ℝ W x (axis i) j = fderiv ℝ W x (axis j) i) :
    ∃ v : X → ℝ, ContDiff ℝ ∞ v ∧ D₁ v = W := by
  let L : X →L[ℝ] X →L[ℝ] ℝ := innerSL ℝ
  have hs : ContDiffOn ℝ ∞ (L ∘ W) univ := (L.contDiff.comp hW).contDiffOn
  have ha (v : X) (i) : L v (axis i) = v i := by
    change ⟪v,axis i⟫ = _
    simp [axis,EuclideanSpace.inner_single_right]
  have hd (x : X) (_ : x ∈ (univ : Set X)) (u v : X) :
      fderiv ℝ (L ∘ W) x u v = fderiv ℝ (L ∘ W) x v u := by
    have hh := (L.hasFDerivAt.comp x (hW.differentiable (by simp) x).hasFDerivAt).fderiv
    have hb (i j) : fderiv ℝ (L ∘ W) x (axis i) (axis j) =
        fderiv ℝ (L ∘ W) x (axis j) (axis i) := by
      rw [hh,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,ha,ha,hc i j]
    rw [← Sobolev.sum_coord_axis u,← Sobolev.sum_coord_axis v]
    simp only [map_sum,map_smul,sum_apply,smul_apply,Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
      rw [hb j i,smul_comm]
  obtain ⟨v,hv,he⟩ := smooth_primitive isOpen_univ (convex_univ) hs hd
  refine ⟨v,contDiffOn_univ.mp hv,?_⟩
  funext x
  apply PiLp.ext
  intro i
  change fderiv ℝ v x (axis i) = _
  rw [(he x (mem_univ x)).fderiv]
  exact ha (W x) i

theorem NoDiv.classical (h : NoDiv W) (hW : ContDiff ℝ ∞ W) (x : X) :
    (∑ i, fderiv ℝ (fun y => W y i) x (axis i)) = 0 := by
  refine Harmonic.Finish.Energy.divergence_zero hW ?_ x
  intro φ
  rw [Elliptic.QuotientEnergy.pair_test
    (hW.continuous.locallyIntegrable.locallyIntegrableOn _) φ]
  simpa only [Sobolev.testD_cons,Sobolev.testD_nil] using h φ

end Curvature.Weighted.Anchored
