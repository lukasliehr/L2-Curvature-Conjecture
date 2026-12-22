import Curvature.Initial.ShellIntegration.Support
import Curvature.Initial.Differentiate
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# The lapse times the unit normal on the signed branch

Lemma 60.3 (`st:initial-frequency:second-ibp-lemma`). The
transport direction is computed with the actual auxiliary metric
and has phase derivative one. All qualitative bounds below may
depend on the smooth data. They are used only for the integral
identities and do not enter the final estimate.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal Real InnerProductSpace ContDiff Topology Manifold ComplexConjugate Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ShellIntegration
open Angular (Sphere Space)
open ScalarAssembly (AngleSupport BallSupport Phase A1 Width Fine Partitions extended pair)
open Inversion (Seed Sign Amplitude p)
open Bounds (D Bounded)
open Parabolic.Graph (Field)
open Differentiate (unit unit_apply normalization partialX)
open ScalarSigns (timesRadius timesRadius_ae)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


variable {g : Field} {u : Seed} {R₀ : ℝ} (a : Phase g u R₀) (σ : Sign)
    {b : Amplitude}
local notation "M" => ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2)

open Inversion (G q c)
open Sobolev (axis)

def X (z : Space × Sphere) : Space :=
  (a.signed σ).a z.2 z.1 • (a.signed σ).N z.2 z.1

def flux (b : Amplitude) (j : Fin 3) : Amplitude :=
  fun z => b z * ((X a σ z j : ℝ) : ℂ)

def divergence (b : Amplitude) : Amplitude :=
  ∑ j : Fin 3, partialX j (flux a σ b j)

def Exterior (b : Amplitude) : Prop :=
  ∃ L : ℝ, ∀ x : Space, L < ‖x‖ → ∀ w : Sphere, ∀ i : Fin 3, partialX i b (x,w) = 0

theorem X_phase (w : Sphere) (x : Space) :
    fderiv ℝ (fun y => p u σ (y,w)) x (X a σ (x,w)) = 1 := by
  let t := (a.signed σ).phase w
  have ht : x ∈ (a.signed σ).cartesian.Ω := mem_univ x
  change fderiv ℝ t.u x (t.a x • t.N x) = _
  rw [map_smul,t.du_normal ht,smul_eq_mul,mul_inv_cancel₀ (t.a_pos ht).ne']

theorem leading_sum (b : Amplitude) (z : Space × Sphere) :
    ∑ j, Differentiate.leading (p u σ) (flux a σ b j) j z = b z := by
  obtain ⟨x,w⟩ := z
  have he := X_phase a σ w x
  conv_lhs at he => rw [← Sobolev.sum_coord_axis (X a σ (x,w))]
  simp only [map_sum,map_smul,smul_eq_mul] at he
  simp only [Differentiate.leading,flux,partialX,mul_assoc,← Finset.mul_sum,
    ← Complex.ofReal_mul,← Complex.ofReal_sum,he,Complex.ofReal_one,mul_one]

variable (ha : A1 u R₀)
include ha

theorem X_exterior {x : Space} (hx : R₀ ≤ ‖x‖) (w : Sphere) : X a σ (x,w) = w.val := by
  let d := a.prepared (ε := 1) ⟨one_pos,le_rfl⟩ ha
  change d.a σ w x • d.N σ w x = _
  have he : d.a σ w x = 1 := by rw [← inv_inj,← d.c_eq,d.c_exterior σ w hx,inv_one]
  rw [he,d.N_eq,d.c_exterior σ w hx,d.grad_eq,G,a.exterior x hx,
    inv_one,inv_one,euclideanOperator_one,d.q_exterior σ w hx,one_smul,one_smul]

theorem X_smooth : ContMDiff M 𝓘(ℝ,Space) ∞ (X a σ) := by
  let d := a.prepared (ε := 1) ⟨one_pos,le_rfl⟩ ha
  have hs : ContMDiff M 𝓘(ℝ,ℝ) ∞ (fun z : Space × Sphere => d.a σ z.2 z.1) := by
    have he (z : Space × Sphere) : d.a σ z.2 z.1 = (c g u σ z)⁻¹ := by
      rcases z with ⟨x,w⟩
      rw [d.c_eq,inv_inv]
    rw [funext he]
    exact (Inversion.c_smooth d.data a.metric σ).inv₀ (fun z => (Inversion.c_pos d.data a.metric σ z).ne')
  have hg : ContDiff ℝ ∞ (RicciCoordinates.field (G g)) :=
    contDiffOn_univ.mp (RicciCoordinates.field_regular a.metric.inverse.smooth.contDiffOn)
  let L := (InnerProductSpace.toDual ℝ Space).symm
  have he (z : Space × Sphere) : d.grad σ z.2 z.1 =
      L (RicciCoordinates.field (G g) z.1 (q u σ z)) := by
    rcases z with ⟨x,w⟩
    apply ext_inner_right ℝ
    intro v
    rw [d.grad_eq]
    change _ = ⟪(InnerProductSpace.toDual ℝ Space).symm
      (RicciCoordinates.form (G g x) (q u σ (x,w))),v⟫_ℝ
    rw [InnerProductSpace.toDual_symm_apply,RicciCoordinates.form_symm
      (Matrix.isHermitian_iff_isSymm.mp (a.metric.inverse.positive x).isHermitian),
      Parabolic.Graph.form_inner,real_inner_comm]
  have hgrad : ContMDiff M 𝓘(ℝ,Space) ∞ (fun z : Space × Sphere => d.grad σ z.2 z.1) := by
    rw [funext he]
    exact L.contDiff.contMDiff.comp ((hg.contMDiff.comp contMDiff_fst).clm_apply
      (Inversion.q_smooth d.data σ))
  exact hs.smul (hs.smul hgrad)

theorem flux_smooth (hs : ContMDiff M 𝓘(ℝ,ℂ) ∞ b) (j : Fin 3) :
    ContMDiff M 𝓘(ℝ,ℂ) ∞ (flux a σ b j) := by
  have hc : ContDiff ℝ ∞ (fun z : ℂ × ℝ => z.1 * (z.2 : ℂ)) :=
    contDiff_fst.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)
  exact hc.contMDiff.comp (hs.prodMk_space
    ((EuclideanSpace.proj j).contDiff.contMDiff.comp (X_smooth a σ ha)))

include a in
theorem phase_bound (w : Sphere) :
    ∃ B : ℝ, ∀ x, ‖fderiv ℝ (fun y => p u σ (y,w)) x‖ ≤ B := by
  let d := a.prepared (ε := 1) ⟨one_pos,le_rfl⟩ ha
  have hc : Continuous (fun x => q u σ (x,w)) :=
    (Inversion.q_smooth d.data σ).continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Space) R₀).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 B,fun x => ?_⟩
  have he : ‖fderiv ℝ (fun y => p u σ (y,w)) x‖ = ‖q u σ (x,w)‖ :=
    (Optical.NormalData.column_norm _).symm
  rw [he]
  rcases le_total R₀ ‖x‖ with hx|hx
  · rw [d.q_exterior σ w hx,norm_eq_of_mem_sphere]
    exact le_max_left ..
  exact (hB x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_right ..)

end Curvature.Initial.ShellIntegration
