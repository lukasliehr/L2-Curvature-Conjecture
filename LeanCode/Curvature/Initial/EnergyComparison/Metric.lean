import Curvature.Initial.EnergyComparison.Constants
import Curvature.Initial.EnergyComparison.Cutoff

/-!
# Comparison of ordinary and covariant Hessians

The measure classes agree, so choosing the representative in
Cartesian L² does not impose extra conditions on metric data.
Both extended derivative costs are infinite if there is no such
representative. The subsequent comparison uses the lower and upper
bounds only after the finite-gradient criterion has been verified.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.EnergyComparison
open Parabolic.Graph (Field)
open Inversion (X G η n₁)
open FIO (Scalar)
open FIO.Spectral (Energy)
open FIO.Homogeneous (Dot Hessian Partials)
open Sobolev (L2Class axis Gradient HasWeakGradient HasWeakDeriv S₃)
open MetricCoefficients (One Two Gamma Gamma_mul scalarNorm oneNorm twoNorm)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {g : Field}

variable {F : Covectors} {H Y : Tensors} {P : Covectors} {v : Scalar}

theorem weak_eq (hy : Weak F Y) (hh : Covariant g F H) :
    ⇑Y =ᵐ[volume] ⇑H + connection g F := by
  have he := HasWeakGradient.unique hy hh
  rwa [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at he

theorem hessian_component (hh : Covariant g F H) (i j : Fin 3) :
    HasWeakDeriv volume ⊤ [axis i] (fun x => F x j)
      (fun x => H x i j + ∑ k, (RicciCoordinates.Γ g k i j x:ℂ) * F x k) :=
  (hh.2 i).postcomp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) j)


variable (hg : Inversion.Metric g) (hη : η g ≤ 1/2)
    (hsmall : 9 * ENNReal.ofReal S₃ * n₁ (G g) ≤ 1/4)

include hg hη

theorem metric_second_finite_iff (F : Covectors) :
    metricSecond g F < ⊤ ↔ ∃ V : X → Two, AEStronglyMeasurable V (Continuity.dV g) ∧
      twoNorm g V < ⊤ ∧ HasWeakGradient ⊤ F (V + connection g F) := by
  have ha := MetricCoefficients.volume_equivalent hg
  have ht (T : Tensors) : twoNorm g T < ⊤ :=
    (MetricCoefficients.two_iff hg hη (Lp.memLp T).1).mpr (Lp.memLp T)
  rw [metricSecond,cost_finite ht]
  constructor
  · rintro ⟨H,hh⟩
    exact ⟨H,(Lp.memLp H).1.mono_ac ha.1,ht H,hh⟩
  rintro ⟨V,hV,hn,hw⟩
  have hm := (MetricCoefficients.two_iff hg hη (hV.mono_ac ha.2)).mp hn
  refine ⟨hm.toLp V,hw.1,fun i => (hw.2 i).congr .rfl (ae_restrict_of_ae ?_)⟩
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [Pi.add_apply,Pi.add_apply,hx]

theorem metric_first_finite_iff (v : Scalar) :
    metricFirst g v < ⊤ ↔ ∃ V : X → One, AEStronglyMeasurable V (Continuity.dV g) ∧
      oneNorm g V < ⊤ ∧ HasWeakGradient ⊤ v V := by
  have ha := MetricCoefficients.volume_equivalent hg
  have ht (T : Covectors) : oneNorm g T < ⊤ :=
    (MetricCoefficients.one_iff hg hη (Lp.memLp T).1).mpr (Lp.memLp T)
  rw [metricFirst,cost_finite ht]
  constructor
  · rintro ⟨P,hp⟩
    exact ⟨P,(Lp.memLp P).1.mono_ac ha.1,ht P,hp⟩
  rintro ⟨V,hV,hn,hw⟩
  have hm := (MetricCoefficients.one_iff hg hη (hV.mono_ac ha.2)).mp hn
  refine ⟨hm.toLp V,hw.1,fun i => (hw.2 i).congr .rfl (ae_restrict_of_ae ?_)⟩
  exact hm.coeFn_toLp.symm.mono fun _ hx => congrArg (fun z : One => z i) hx

include hsmall

theorem hessian_bounds (hy : Weak F Y) (hh : Covariant g F H) :
    ‖Y‖ₑ ≤ ‖H‖ₑ + 1/4 * ‖Y‖ₑ ∧ ‖H‖ₑ ≤ ‖Y‖ₑ + 1/4 * ‖Y‖ₑ := by
  have he := weak_eq hy hh
  have he' : ⇑H =ᵐ[volume] ⇑Y - connection g F := by
    filter_upwards [he] with x hx
    rw [Pi.sub_apply,hx,Pi.add_apply,add_sub_cancel_right]
  have hb := connection_small hg hη hsmall (Lp.memLp F) (Lp.memLp Y) hy
  have hm := connection_ae hg (Lp.memLp F).1
  rw [Lp.enorm_def,Lp.enorm_def]
  constructor
  · refine (eLpNorm_congr_ae he).trans_le ?_
    exact (eLpNorm_add_le (Lp.memLp H).1 hm (by norm_num)).trans (add_le_add_right hb _)
  · refine (eLpNorm_congr_ae he').trans_le ?_
    exact (eLpNorm_sub_le (Lp.memLp Y).1 hm (by norm_num)).trans (add_le_add_right hb _)

theorem position (F : Covectors) : Comparable (second F) (metricSecond g F) := by
  by_cases hv : ∃ Y, Weak F Y
  · obtain ⟨Y,hy⟩ := hv
    obtain ⟨H,hh⟩ := covariant_of_weak hg hη hsmall hy
    obtain ⟨hl,hu⟩ := hessian_bounds hg hη hsmall hy hh
    rw [second_eq hy,metricSecond_eq hh]
    have h := MetricCoefficients.two_comparison hg hη H
    rw [← Lp.enorm_def] at h
    exact perturb enorm_lt_top enorm_lt_top h hl hu
  have hm : ¬∃ H, Covariant g F H := fun ⟨_,hh⟩ =>
    hv (weak_of_covariant hg hη hsmall hh)
  rw [second,metricSecond,cost_empty _ hv,cost_empty _ hm]
  simp [Comparable]

end Curvature.Initial.EnergyComparison
