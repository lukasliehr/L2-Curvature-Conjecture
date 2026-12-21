import Curvature.Weighted.Elliptic.GraphRecovery.Transfer

/-!
# Uniform coefficients on the enlarged supports

Step 1 of `st:fm016-3:graph-recovery`. Metric differentiability
away from the directly bounded regions is quantified using the
compact transition patches of the fixed atlas.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Weighted.Elliptic
open Harmonic (metricMatrix)
open Harmonic.MetricChange (jac changed)
open Extension.Ball.Density (D₁)
open RicciCoordinates (Mat)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
open Curvature.Elliptic.CZ (Sym mem_Sym_iff spectral_size)
open Harmonic.MetricChange (smooth_jac)
namespace AtlasData
variable (A : AtlasData hg) {V : M → ℝ} (q : A.Index) {x : X}

theorem chart_spectral (hx : x ∈ (A.chart q).target) :
    metricMatrix (A.chart q) g x ∈ Sym 3 A.Λ⁻¹ A.Λ := by
  refine mem_Sym_iff.mpr ⟨(Harmonic.coordinate_metric hg (A.atlas q)).symm hx,fun v => ?_⟩
  rw [Harmonic.metric_quadratic]
  exact (A.comparison q).bound x ((A.chart q).image_source_eq_target.symm.subset hx) v

theorem inverse_spectral (hx : x ∈ (A.chart q).target) :
    (metricMatrix (A.chart q) g x)⁻¹ ∈ Sym 3 A.Λ⁻¹ A.Λ := by
  obtain ⟨hs,h⟩ := mem_Sym_iff.mp (A.chart_spectral q hx)
  have he := (positive_matrix_bounds hs (inv_pos.mpr (one_pos.trans_le A.one))
    (Recovery.order A.one) h).2.2
  rw [inv_inv] at he
  exact mem_Sym_iff.mpr ⟨hs.inv,he⟩

theorem metric_value (hx : x ∈ (A.chart q).target) :
    ‖metricMatrix (A.chart q) g x‖ ≤ 3*A.Λ := by
  have hh := (spectral_size (A.chart_spectral q hx) (inv_pos.mpr (one_pos.trans_le A.one))
    (Recovery.order A.one)).1
  rw [Nat.cast_ofNat] at hh
  have hl := one_pos.trans_le A.one
  exact le_of_sq_le_sq (hh.trans (by nlinarith [sq_nonneg A.Λ])) (by positivity)

theorem core_Dg (hb : A.Bg < ⊤) (j : Fin A.nc) (hx : x ∈ Metric.ball (0:X) 2) :
    A.Dg (.inr j) x ≤ A.Bg.toReal := by
  rw [← ENNReal.ofReal_le_iff_le_toReal hb.ne]
  refine le_trans (b := A.Gc) ?_ le_add_self
  exact le_iSup_of_le j (le_iSup_of_le x (le_iSup
    (fun _ : x ∈ Metric.ball (0:X) 2 => ENNReal.ofReal (A.Dg (.inr j) x)) hx))

theorem end_Dg (hb : A.Bg < ⊤) (i : Fin A.ne) (hx : 2*A.R₀ < ‖x‖) :
    A.Dg (.inl i) x ≤ A.Bg.toReal := by
  rw [← ENNReal.ofReal_le_iff_le_toReal hb.ne]
  refine le_trans (b := A.Ge) ?_ le_self_add
  exact le_iSup_of_le i (le_iSup_of_le x (le_iSup
    (fun _ : x ∈ (exterior (2*A.R₀) : Set X) => ENNReal.ofReal (A.Dg (.inl i) x)) hx))

theorem transition_Dg (hb : A.Bg < ⊤) (j : Fin A.nc)
    (hx : x ∈ A.transitionPatch q j) :
    A.Dg q x ≤ GraphRecovery.transferCost A.Λ A.Bg.toReal (A.transitionCost q) := by
  let c := A.chart q
  let d := A.cores j
  let P := c.symm.trans d
  let T := A.transitionMap q j
  have hs : x ∈ c.target := A.innerPatch_target _ hx.1
  obtain ⟨hp,hy⟩ := A.patch_maps q j hx
  have hm : x ∈ P.source := ⟨hs,hp⟩
  have hh : ContDiffOn ℝ ∞ T P.source := transition (A.atlas q) (A.core_atlas j)
  have he : metricMatrix c g =ᶠ[𝓝 x] changed (metricMatrix d g) T := by
    filter_upwards [P.open_source.mem_nhds hm] with y hz
    exact Harmonic.metricMatrix_changed (A.core_atlas j) (A.atlas q) _ hz.1 hz.2
  have hx' : T x ∈ (A.chart (.inr j)).target := d.map_source hp
  have hD : ‖D₁ (metricMatrix d g) (T x)‖ ≤ A.Bg.toReal := by
    exact (A.Dg_eq (.inr j) (T x)).symm.trans_le (A.core_Dg hb j hy)
  rw [A.Dg_eq]
  have h1 : D₁ (metricMatrix c g) x = D₁ (changed (metricMatrix d g) T) x :=
    congrArg Extension.Ball.Density.first (he.fderiv_eq (𝕜 := ℝ))
  change ‖D₁ (metricMatrix c g) x‖ ≤ _
  rw [h1]
  exact GraphRecovery.transfer (hh.contDiffAt (P.open_source.mem_nhds hm))
    ((smooth_jac P.open_source hh).contDiffAt (P.open_source.mem_nhds hm))
    ((Harmonic.smooth_metricMatrix hg (A.core_atlas j)).contDiffAt (d.open_target.mem_nhds hx'))
    (A.transition_bound q (.inr j) hs hp) (A.jacobian_bound q j hx)
    (A.metric_value (.inr j) hx') hD

theorem near_Dg (hb : A.Bg < ⊤) (hx : x ∈ A.near q) : A.Dg q x ≤ A.nearCost q A.Λ A.Bg := by
  obtain ⟨hc,he⟩ := A.near_control q hx
  cases q with
  | inr j => exact (A.core_Dg hb j hc).trans (A.nearCost_ge _ A.one _)
  | inl i =>
    rcases he with hi|hr
    · obtain ⟨j,hj⟩ := A.inner_cover i hi
      exact (A.transition_Dg _ hb j hj).trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)
    · exact (A.end_Dg hb i hr).trans (A.nearCost_ge _ A.one _)

def inverseField (q : A.Index) (x : X) := (metricMatrix (A.chart q) g x)⁻¹

theorem inverse_regular :
    ContDiffOn ℝ 2 (A.inverseField q) (A.chart q).target :=
  (Harmonic.metricMatrix_two hg (A.atlas q)).inverse_regular

theorem near_Dg_le {B : ℝ≥0∞} (hb : B < ⊤) (hle : A.Bg ≤ B)
    (hx : x ∈ A.near q) : A.Dg q x ≤ A.nearCost q A.Λ B := by
  refine (A.near_Dg q (hle.trans_lt hb) hx).trans ?_
  have h₀ := ENNReal.toReal_mono hb.ne hle
  have ht := A.transitionCost_nonneg q
  have hl := one_pos.trans_le A.one
  unfold CoreAtlas.nearCost GraphRecovery.transferCost
  gcongr

set_option maxHeartbeats 450000 in
theorem inverse_gradient {B : ℝ≥0∞} (hb : B < ⊤) (hle : A.Bg ≤ B) (hx : x ∈ A.near q) (v : X) :
    ‖fderiv ℝ (A.inverseField q) x v‖ ≤ (A.Λ ^ 2 * A.nearCost q A.Λ B) * ‖v‖ := by
  have ht := A.near_target q hx
  have h := Harmonic.metricMatrix_two hg (A.atlas q)
  obtain ⟨hs,hc⟩ := mem_Sym_iff.mp (A.chart_spectral q ht)
  have hm := A.near_Dg_le q hb hle hx
  rw [A.Dg_eq] at hm
  unfold inverseField
  rw [MatrixBounds.inverse_derivative (h.diff ht) (h.inv _ ht),neg_mul,neg_mul,
    norm_neg,mul_assoc (A.Λ ^ 2)]
  exact ((Recovery.inverse_norms hs A.one hc).2 (fderiv ℝ (metricMatrix (A.chart q) g) x v)).trans
    (mul_le_mul_of_nonneg_left (Recovery.metric_direction (g := metricMatrix (A.chart q) g) (x := x) hm v) (sq_nonneg _))

end AtlasData
end Curvature.Weighted.Elliptic
