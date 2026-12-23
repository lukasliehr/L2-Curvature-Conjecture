import Curvature.LowReference.Choices.Scales
import Curvature.LowReference.Export.Result
import Curvature.LowReference.ExportGeometry.Bounds

/-!
# The conclusions on orientation, flux and low tensors

For `st:fd180-6:geometry`. The constant is `C_ph = max(2,128C_ray,2C_L)`, which depends only on the
parameters of `st:fd180-5:choices`. For a provisional product of length one and a sign `q = ±1` of
the clock the conclusions are the bounds of the exported slab with its two phases at `(C_ph,η)`, the
cap `z♯` at zero when q is the sign of the datum, the product `Y(τ,x) = X(qτ,x)` with the inverse
`(q t_f,P)`, the generator `q(T_f + σN_{σ,f})` and the measures `n_f dτ dA` of the full faces.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.NormalRecord.PrefixParameters

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Angular (Sphere)
open Harmonic (X)
open Initial.Annulus (Parameters)
open LowReference.Selected (SignedDatum)
open Registration.UnitTime (domain sign)
open Strategy (Sign)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The constant `C_ph = max(C_ang,2C_L)` with `C_ang = max(2,128C_ray)`. -/
def Cph (V : PrefixParameters p) : ℝ := max (max 2 (128 * V.common.Cray)) (2 * V.low.exterior.C)

theorem two_le_Cph (V : PrefixParameters p) : 2 ≤ V.Cph :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem ray_le_Cph (V : PrefixParameters p) : 128 * V.common.Cray ≤ V.Cph :=
  (le_max_right _ _).trans (le_max_left _ _)

theorem exterior_le_Cph (V : PrefixParameters p) : 2 * V.low.exterior.C ≤ V.Cph := le_max_right _ _

namespace Admissible

variable {V : PrefixParameters p} {h : V.Admissible.{u}} {η₀ : ℝ} {hη : η₀ ∈ Ioc (0:ℝ) 1}
    {Y : SignedDatum A (h.signedNumbers hη)} {hY : Y.Prepared V.common.cap.input}

/-- The conclusions of `st:fd180-6:geometry` for the export with the clock `q t_f`, `q = sign b`.
The level `v` of `u_σ` is the level `qσv` of `v_σ^q = qσu_σ`. -/
structure ExportGeometry (R : Y.ProvisionalProduct.{u} hY 1) (b : Bool) : Prop where
  bounds : (R.product.exported b).GeometryBounds (R.product.exportedPhases b) V.Cph Y.η
  cap : sign b = Y.sign.val → (R.product.exported b).Cap Y.datum
  product : ∀ s ∈ (domain b).carrier, ∀ x : X,
    (R.product.exported b).Y (s,x) = R.product.F (sign b * s,x)
  inverse : ∀ q : R.product.M, (R.product.exported b).τ q = sign b * R.product.t q ∧
    (R.product.exported b).P q = R.product.labelMap q
  generator : ∀ (σ : Sign) (θ : Sphere) (q : R.product.M), (R.product.exportedPhase b σ).L θ q =
    sign b • (R.product.spacePhases.signed σ θ).null.L q
  faces : ∀ (σ : Sign) (θ : Sphere) (v : ℝ),
    ((R.product.exportedPhase b σ).μL θ (sign b * σ.val * v)).map Subtype.val =
      (R.product.spacePhases.signed σ θ).face v

/-- The clauses which hold by the construction of the export. -/
theorem export_labels (R : Y.ProvisionalProduct.{u} hY 1) (b : Bool) :
    (sign b = Y.sign.val → (R.product.exported b).Cap Y.datum) ∧
    (∀ s ∈ (domain b).carrier, ∀ x : X,
      (R.product.exported b).Y (s,x) = R.product.F (sign b * s,x)) ∧
    ∀ q : R.product.M, (R.product.exported b).τ q = sign b * R.product.t q ∧
      (R.product.exported b).P q = R.product.labelMap q :=
  ⟨Y.exported_cap R,fun _ hs x => R.product.exported_point b hs x,
    fun q => ⟨rfl,(R.product.exported_product b).2 q⟩⟩

end Admissible

end Curvature.NormalRecord.PrefixParameters
