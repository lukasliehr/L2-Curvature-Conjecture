import Curvature.Optical.Hodge.TraceGradient.Pairing

/-!
# Product rule for the shear energy

The derivative slot stays free. Differentiate the contraction by
metric compatibility, then move the scalar n through the section
derivative of h in order to retain the weighted form n h.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData
open Sharp (X)
open Sharp.Frame (basis SlabField)
open SectionCurl.Commutator (tensor slice_smooth)
open Chart (Form)
open Tensor (oneFormEquiv metricPair)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {z : ℝ × X} {t : ℝ}

local notation "C" => ClosedData.cylinder 0 s X
local notation "R" => 𝓘(ℝ,X)
local notation "J₀" => Time.Domain.closedInterval G.d.lt

theorem h_pair_slice (ht : t ∈ Icc 0 s) :
    (fun y => G.pair G.h G.h (t,y)) =
      (fun y => metricPair ((G.γ_metric ht).flat y) 0 2 (G.h (t,y)) (G.h (t,y))) := by
  funext y
  rw [pair,flat,dif_pos (show (t,y).1 ∈ Icc 0 s from ht)]
  rfl

theorem h_pair_smooth (ht : t ∈ Icc 0 s) :
    ContDiff ℝ ∞ (fun y => G.pair G.h G.h (t,y)) := by
  rw [G.h_pair_slice ht]
  have hs := Optical.smooth_metricPair_on (G.γ_metric ht).toSmoothMetric isOpen_univ
    (G.h_regular ht) (G.h_regular ht)
  exact contDiffOn_univ.mp (contMDiffOn_iff_contDiffOn.mp hs)

theorem h_pair_derivative (hz : z ∈ C) (v : X) :
    fderiv ℝ (fun y => G.pair G.h G.h (z.1,y)) z.2 v =
      2 * metricPair (G.flat z) 0 2 (G.h z) (G.spatial G.h hz.1 z.2 v) := by
  let V : TangentField X X := fun _ => v
  have he := Tensor.act_metricPair_on (G.γ_metric hz.1).toSmoothMetric V isOpen_univ
    (mem_univ z.2) (G.h_regular hz.1) (G.h_regular hz.1)
  have hc : metricPair (G.flat z) 0 2 (G.spatial G.h hz.1 z.2 v) (G.h z) =
      metricPair (G.flat z) 0 2 (G.h z) (G.spatial G.h hz.1 z.2 v) := by
    obtain ⟨e,he⟩ := G.ortho hz
    have hm (i j) : G.flat z (e i) (e j) = if i = j then 1 else 0 :=
      (G.flat_apply hz _ _).trans (he i j)
    rw [Tensor.metricPair_ortho hm,Tensor.metricPair_ortho hm]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [G.h_pair_slice hz.1,two_mul]
  nth_rw 1 [← hc]
  rw [flat,dif_pos hz.1]
  rw [act,mvfderiv,mfderiv_eq_fderiv] at he
  exact he

theorem weighted_derivative (hz : z ∈ C) (v : X) :
    G.spatial G.weighted hz.1 z.2 v =
      G.n z • G.spatial G.h hz.1 z.2 v + oneFormEquiv X (dP G.n z) v • G.h z := by
  have hw : G.weighted = tensor (fun y => G.n y • G.shear y) := by
    funext y
    apply SectionCurl.Commutator.tensor_eq (F := G.weighted) (z := y)
    intro a b
    rw [weighted,show bilinear (G.n y • G.h y) a b = G.n y * bilinear (G.h y) a b from
      SectionCurl.K_apply _ _ _ _,G.h_tensor,SectionCurl.Commutator.tensor_apply]
    rfl
  rw [hw,G.h_tensor]
  apply Optical.ext
  intro u
  rw [value_two,G.spatial_scale G.shear_smooth G.n_smooth hz]
  have ha (F H : Tensor X 0 2) (a b : ℝ) :
      value (a • F + b • H) u = a * bilinear F (u 0) (u 1) + b * bilinear H (u 0) (u 1) := by
    change Tensor.evaluate _ _ _ = _
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact congrArg₂ (· + ·) (congrArg (a * ·) (value_two F u)) (congrArg (b * ·) (value_two H u))
  rw [ha,SectionCurl.Commutator.tensor_apply]

theorem weighted_pair (hz : z ∈ C) (v : X) :
    2 * metricPair (G.flat z) 0 2 (G.h z) (G.spatial G.weighted hz.1 z.2 v) =
      G.n z * fderiv ℝ (fun y => G.pair G.h G.h (z.1,y)) z.2 v +
        2 * oneFormEquiv X (dP G.n z) v * G.pair G.h G.h z := by
  rw [G.weighted_derivative hz,G.h_pair_derivative hz,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,pair]
  ring

end Curvature.Optical.Hodge.Geometry
