import Curvature.Graph.AEAtlas.Basic
import Curvature.WaveAtlas.Cut.Frobenius

/-!
# Full nine-entry lengths in the partition atlas

The graph input uses Euclidean entry arrays. The fixed-atlas tests
use Frobenius matrices and the two ordered arrays of matrix partials.
The packing is an isometry at every derivative order.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Graph.AEAtlas

open Harmonic (X metricMatrix)
open WaveAtlas (derivative deviation)
open WaveAtlas.Cut (pack pack_norm pack_unweighted pack_weighted)
open RicciCoordinates (part hess)
open Sobolev (classicalGradient Gradient)
open Weighted (unweightedNorm weightedNorm)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] {g : BilinearField S Y} {e : OpenPartialHomeomorph Y X}
    {x : X} {U : Weighted.Region}

theorem matrix_local (hg : IsRiemannian S g) (he : e ∈ maximalAtlas S ∞ Y)
    (hu : e.target = (U : Set X)) (m : ℕ) :
    Weighted.LocalSobolev U m (fun x => metricMatrix e g x - 1) := by
  have hs := (Harmonic.smooth_metricMatrix hg he).sub
    (contDiffOn_const (c := (1:Einstein.Mat 3)))
  rw [hu] at hs
  exact Weighted.classical_localSobolev (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl m))

omit [IsManifold S ∞ Y] in
theorem pack_deviation (e : OpenPartialHomeomorph Y X) (g : BilinearField S Y) :
    pack ∘ (fun x => metricMatrix e g x - 1) = deviation e g := by
  funext x
  apply PiLp.ext
  intro i
  change (metricMatrix e g x - 1) i.1 i.2 = _
  rw [Matrix.sub_apply,Matrix.one_apply]
  rfl

theorem unweighted_eq (hg : IsRiemannian S g) (he : e ∈ maximalAtlas S ∞ Y)
    (hu : e.target = (U : Set X)) (m : ℕ) :
    unweightedNorm U m (fun x => metricMatrix e g x - 1) = unweightedNorm U m (deviation e g) := by
  rw [← pack_deviation]
  exact (pack_unweighted pack pack_norm (matrix_local hg he hu m)).symm

theorem weighted_eq (hg : IsRiemannian S g) (he : e ∈ maximalAtlas S ∞ Y)
    (hu : e.target = (U : Set X)) (m : ℕ) (δ : ℝ) :
    weightedNorm U m δ (fun x => metricMatrix e g x - 1) = weightedNorm U m δ (deviation e g) := by
  rw [← pack_deviation]
  exact (pack_weighted pack pack_norm (matrix_local hg he hu m) δ).symm

theorem first_entry (hg : IsRiemannian S g) (he : e ∈ maximalAtlas S ∞ Y)
    (hx : x ∈ e.target) (i : Fin 3) :
    derivative e g x i = pack (part i (metricMatrix e g) x) := by
  have hd := ((Harmonic.smooth_metricMatrix hg he).contDiffAt
    (e.open_target.mem_nhds hx)).differentiableAt (by simp)
  change fderiv ℝ (pack ∘ metricMatrix e g) x (Sobolev.axis i) = _
  rw [(pack.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
  rfl

theorem second_entry (hg : IsRiemannian S g) (he : e ∈ maximalAtlas S ∞ Y)
    (hx : x ∈ e.target) (i j : Fin 3) :
    classicalGradient (derivative e g) x i j = pack (hess (metricMatrix e g) x i j) := by
  let L := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => EndChart.Array) j
  have hgs : Atlas.SmoothEntries Initial.basis g :=
    fun _ h => (Atlas.smooth_entries_iff Initial.basis).mpr (hg.chart_metric h).smooth
  have hd := ((WaveAtlas.derivative_smooth he hgs).contDiffAt
    (e.open_target.mem_nhds hx)).differentiableAt (by simp)
  have hs : ContDiffOn ℝ ∞ (part j (metricMatrix e g)) e.target :=
    ((Harmonic.smooth_metricMatrix hg he).fderiv_of_isOpen e.open_target (by simp)).clm_apply
      contDiffOn_const
  have ht := (hs.contDiffAt (e.open_target.mem_nhds hx)).differentiableAt (by simp)
  have hh : L ∘ derivative e g =ᶠ[𝓝 x] pack ∘ part j (metricMatrix e g) :=
    (e.open_target.eventually_mem hx).mono fun _ hy => first_entry hg he hy j
  have h := (L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv.symm.trans
    (hh.fderiv_eq.trans (pack.hasFDerivAt.comp x ht.hasFDerivAt).fderiv)
  exact congrArg (fun T : X →L[ℝ] EndChart.Array => T (Sobolev.axis i)) h

theorem first_length (hg : IsRiemannian S g) (he : e ∈ maximalAtlas S ∞ Y) (hx : x ∈ e.target) :
    √(∑ i, ‖part i (metricMatrix e g) x‖^2) = ‖derivative e g x‖ := by
  conv_rhs => rw [← Real.sqrt_sq (norm_nonneg _),PiLp.norm_sq_eq_of_L2]
  simp only [first_entry hg he hx,pack_norm]

theorem second_length (hg : IsRiemannian S g) (he : e ∈ maximalAtlas S ∞ Y) (hx : x ∈ e.target) :
    √(∑ i, ∑ j, ‖hess (metricMatrix e g) x i j‖^2) =
      ‖classicalGradient (derivative e g) x‖ := by
  conv_rhs => rw [← Real.sqrt_sq (norm_nonneg _)]
  simp only [PiLp.norm_sq_eq_of_L2,second_entry hg he hx,pack_norm]

end Curvature.Graph.AEAtlas
