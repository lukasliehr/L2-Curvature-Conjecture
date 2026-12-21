import Curvature.Introduction.Development.PhysicalWindow
import Curvature.Introduction.Development.Datum
import Curvature.Green.LogLapse.Basic
import Curvature.Harmonic.Change

/-!
# The lapse equation on the full fibre

For `st:a2-physical-low:packet`, transfer the equation on the
labels through the slice diffeomorphism. Use matched charts so
the divergence form Laplacian sees identical coefficients on
a neighbourhood of the evaluation point.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature
open Harmonic (X laplacian laplace_chart metricMatrix)
open Temporal (Leaf)
local notation "S" => 𝓘(ℝ,X)

namespace IsometricPullback
open RicciCoordinates (laplace part flux density Mat)

private theorem laplace_metric_germ {G H : X → Mat 3} {x : X} (he : G =ᶠ[𝓝 x] H)
    (u : X → ℝ) : laplace G u x = laplace H u x := by
  unfold laplace
  rw [show density G x = density H x by rw [density,density,he.eq_of_nhds]]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  unfold part
  refine congrArg (fun L : X →L[ℝ] ℝ => L _) (Filter.EventuallyEq.fderiv_eq ?_)
  filter_upwards [he] with y hy
  simp only [flux, density, hy]

theorem laplacian_pull {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace X N] [IsManifold S ∞ M] [IsManifold S ∞ N]
    (e : Diffeomorph S S M N ∞) {g : BilinearField S M} {h : BilinearField S N}
    (hg : IsRiemannian S g) (hh : IsRiemannian S h)
    (he : inducedField S S e h = g) {n : N → ℝ} (hn : ContMDiff S 𝓘(ℝ) ∞ n) (x : M) :
    laplacian hg (n ∘ e) x = laplacian hh n (e x) := by
  let χ := chartAt X (e x)
  have hc : χ ∈ maximalAtlas S ∞ N := chart_mem_maximalAtlas (e x)
  have hp : e x ∈ χ.source := mem_chart_source _ _
  have h₂ : (2:ℕ∞ω) ≤ ∞ := by simpa using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  have hn' := hn.of_le h₂
  have hm := (hn.comp e.contMDiff).of_le h₂
  have hf : n ∘ e ∘ (chart e χ).symm = n ∘ χ.symm := by ext y; simp
  have ha : metricMatrix (chart e χ) g =ᶠ[𝓝 (χ (e x))] metricMatrix χ h := by
    filter_upwards [χ.open_target.mem_nhds (χ.map_source hp)] with y hy
    rw [metricMatrix, metricMatrix, coefficients e he hc hy]
  rw [← laplace_chart hg (chart_atlas e hc) hp isOpen_univ hm.contMDiffOn (mem_univ _),
    ← laplace_chart hh hc hp isOpen_univ hn'.contMDiffOn (mem_univ _),
    Function.comp_assoc, hf, chart_apply]
  exact laplace_metric_germ ha _

end IsometricPullback

namespace Development
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

def leafLapse (_d : Development D I J g t ι F) (s : J) (p : Leaf J.toDomain t s) :=
  lapse I g t p.val

theorem leafLapse_positive (s : J) (p : Leaf J.toDomain t s) :
    0 < d.leafLapse s p := d.space.slab.lapse_pos p.val

theorem leaf_laplacian (s : J) (p : Leaf J.toDomain t s) :
    laplacian (d.space.slab.slice_metric s) (d.leafLapse s) p =
      Green.LogLapse.V (d.space.slab.slice_metric s) (Tensor.ofFormField (d.space.spacelike s).k) p *
        d.leafLapse s p := by
  obtain ⟨x, rfl⟩ := (d.slice s).surjective p
  let e := d.slice s
  let γ := d.product.riemannian d.space s
  let G := d.space.slab.slice_metric s
  have he := (d.product.metric_pullback d.space s).symm
  have hk := (d.product.second_pullback d.space s).symm
  have hm := IsometricPullback.laplacian_pull e γ G he (d.lapse_smooth s) x
  have hv : Initial.normSq γ (d.product.second d.space s.val) x =
      Green.LogLapse.V G (Tensor.ofFormField (d.space.spacelike s).k) (e x) := by
    rw [Initial.normSq, IsometricPullback.form e hk, IsometricPullback.tensorNorm e γ G he]
    rfl
  exact hm.symm.trans ((d.maximal_lapse s x).trans (by rw [hv, mul_comm]; rfl))

end Development
end Curvature
