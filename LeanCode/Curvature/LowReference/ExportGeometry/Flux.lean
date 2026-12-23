import Curvature.LowReference.ExportGeometry.Observer

/-!
# The full faces of the export

For `st:fd180-6:geometry`. For `v_σ^q = qσu_σ` and the clock `τ = qt` the generator of the export is
`L^q = q(T + σN_σ)`. The face `{v_σ^q = qσv}` is the face `{u_σ = v}` with the same measure
`n dt dA`, both caps included. The contraction of the curvature with `L^q` has the length of the
one with `T + σN_σ`, so the flux of the export is the largest flux of the forward product.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference.Selected.SelectedProduct

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Angular (Sphere)
open Export
open ExportGeometry
open Initial.Annulus (Parameters)
open Registration.UnitTime (domain sign)
open Strategy (Sign)
open Terminal (InputChoices PreparedInput)

local notation "A₄" => 𝓡∂ 4

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p} {N : BufferNumbers} {D : PreparedInput P}
    (R : SelectedProduct.{u} N D 1) (b : Bool) (σ : Sign) (θ : Sphere)

/-- `L^q = q(T + σN_σ)`. -/
theorem exported_generator (q : R.M) : (R.exportedPhase b σ).L θ q =
    sign b • (R.spacePhases.signed σ θ).null.L q := by
  have hs : Coarea.slope A₄ R.g (R.signedClock b) (R.exportPhase b σ θ) q =
      Coarea.slope A₄ R.g R.t (fun q => R.spacePhases.u σ (q,θ)) q := R.exportPhase_slope b σ θ q
  have hg : Coarea.sliceGradient A₄ R.g (R.signedClock b) (R.exportPhase b σ θ) q =
      (sign b * σ.val) • Coarea.sliceGradient A₄ R.g R.t (fun q => R.spacePhases.u σ (q,θ)) q :=
    (changed_gradient (R.toExport b) R.forward_maximal.space.slab.clock q).trans
      (Coarea.sliceGradient_scale _ ((R.spacePhases.signed σ θ).smooth_u.mdifferentiable q))
  rw [(R.spacePhases.signed σ θ).null_L q,smul_add,smul_smul]
  refine congrArg₂ (· + ·) (R.exported_normal b q) ?_
  change -(-(Coarea.slope A₄ R.g (R.signedClock b) (R.exportPhase b σ θ) q)⁻¹ •
    Coarea.sliceGradient A₄ R.g (R.signedClock b) (R.exportPhase b σ θ) q) = _
  rw [neg_smul,neg_neg,hs,hg,smul_smul]
  exact congrArg (· • _) ((fun x => by ring :
    ∀ x : ℝ, x⁻¹ * (sign b * σ.val) = sign b * (σ.val / x)) _)

/-- The length of the contraction with the generator. -/
theorem exported_fluxLength (q : R.M) : (R.exportedPhase b σ).fluxLength θ q =
    R.slab.firstLength q ((R.spacePhases.signed σ θ).null.L q) :=
  observer_insert_even R.slab.metric (normal_unit (R.slab.maximal.timelike q)) _ (sign_square b)
    (R.exported_normal b q) (R.exported_generator b σ θ q) _

/-- The faces carry the measures of the forward product. -/
theorem exported_face (v : ℝ) :
    ((R.exportedPhase b σ).μL θ (sign b * σ.val * v)).map Subtype.val =
      (R.spacePhases.signed σ θ).face v := by
  have hσ : σ.val ≠ 0 := (R.spacePhases.signed σ θ).sign_ne
  refine face_area (R.spacePhases.signed σ θ).null ((R.exportedPhase b σ).setting θ)
    (sign_cases b) (domain_iff b)
    (fun q => (R.toExport b).lapse_eq R.forward_maximal.space.slab.clock q) fun s => ?_
  ext q
  change sign b * R.t q = s ∧ sign b * σ.val * R.spacePhases.u σ (q,θ) = sign b * σ.val * v ↔
    R.t q = sign b * s ∧ -σ.val * R.spacePhases.u σ (q,θ) = -σ.val * v
  refine and_congr ⟨fun h => ?_,fun h => ?_⟩ ?_
  · rw [← h,sign_cancel]
  · rw [h,sign_cancel]
  · rw [mul_right_inj' (left_ne_zero_of_mul_eq_one (factor_square b σ)),
      mul_right_inj' (neg_ne_zero.mpr hσ)]

/-- The flux of the export through a full face. -/
theorem exported_flux (v : ℝ) :
    eLpNorm (fun q : (R.exportedPhase b σ).face θ (sign b * σ.val * v) =>
      (R.exportedPhase b σ).fluxLength θ q.val) 2
        ((R.exportedPhase b σ).μL θ (sign b * σ.val * v)) =
      eLpNorm (fun q => R.slab.firstLength q ((R.spacePhases.signed σ θ).null.L q)) 2
        ((R.spacePhases.signed σ θ).face v) := by
  have hm : MeasurableSet {q | (R.exportedPhase b σ).u θ q = sign b * σ.val * v} :=
    (isClosed_eq (Coarea.scalar_contMDiff ((R.exportedPhase b σ).setting θ).smooth_u).continuous
      continuous_const).measurableSet
  refine ((MeasurableEmbedding.subtype_coe hm).eLpNorm_map_measure
    (g := (R.exportedPhase b σ).fluxLength θ) (p := 2)
    (μ := (R.exportedPhase b σ).μL θ (sign b * σ.val * v))).symm.trans ?_
  refine (congrArg (fun μ => eLpNorm ((R.exportedPhase b σ).fluxLength θ) 2 μ)
    (R.exported_face b σ θ v)).trans ?_
  exact congrArg (fun f => eLpNorm f 2 _) (funext (R.exported_fluxLength b σ θ))

end Curvature.LowReference.Selected.SelectedProduct
