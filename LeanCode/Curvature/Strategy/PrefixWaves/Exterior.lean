import Curvature.Strategy.PrefixInputs.Inputs
import Curvature.Strategy.RowAgreement.Result
import Curvature.Strategy.Selected.Cap

/-!
# The exterior record and the sizes of a selected datum

For Step 1 of `st:a28-optical-prefix:main`. Below thresholds `d_ext, m_ext ∈ (0,1]`, which depend on
the extension choices only, every selected datum supplies the adapted frame in normal labels, the
exterior data on its product and phases with `Λ = 2e^{2d_*}`, the paths of the lapse in the sum norm
and of its gradient in `L²(dx)`, the conclusions of the normal graph theorem at `Q = Λ`, and the
chain of the sizes. The running rows of two selected data agree on every common prefix.
-/

open MeasureTheory Set Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Strategy.PrefixWaves

open Harmonic (X)
open NormalGraph (labelFrame prefixConstant)
open Provisional
open RowAgreement (PrefixAgree)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
  {p : Initial.Annulus.Parameters A} {P : Choices p} {q : Selected.Numbers}

/-- The conclusions of `st:a28-optical-prefix:main` on the product, frame and sizes of a selected
datum. The normal labels are the coordinates `(t,x) ↦ 𝒳(t,x)` of the development. -/
structure ExteriorOutputs (Y : Selected.Datum.{u} P q) : Prop where
  /-- The frame `e_i(t,x)` in normal labels is the unique one whose image under the spatial
  differential of `𝒳` is the given ambient spatial frame. -/
  frame : ∀ t ∈ Icc 0 Y.S, ∀ (x : X) (i : Fin 3) (v : X),
    mfderiv 𝓘(ℝ,X) (𝓡∂ 4) (NormalLapse.leaf (Y.R.S.coords Y.R.label) t) x v =
        Y.R.S.frame (Y.R.S.coords Y.R.label (t,x)) i.succ ↔ v = labelFrame Y.framed t x i
  /-- The exterior data of `st:fm152-2:exterior-data` with `Λ = 2e^{2d_*}`. -/
  exterior : Nonempty (ExteriorData P.toPreparation Y.input Y.threshold (prefixConstant q.d)
    Y.geometry.transported)
  /-- `1 - n ∈ C¹([0,S];{f ∈ L⁶ : D_xf ∈ L²})` in the sum norm. -/
  lapse_path : Y.LapsePath
  /-- `D_xn ∈ C¹([0,S];L²(dx;ℝ³))`. -/
  gradient_path : Y.framed.GradientPath
  /-- `m ≤ 1`, and all conclusions of `st:a28-normal-graph:prefix` at `Q = 2e^{2d_*}`. -/
  normal_graph : ∃ hm : q.m ≤ 1, type_of% (Y.normal_graph hm)
  /-- `ε_in ≤ 2d_CE ≤ ε ≤ m ≤ η`. -/
  sizes : Y.input.d.η.toReal ≤ 2 * Selected.weight Y.D ∧ 2 * Selected.weight Y.D ≤ q.ε ∧
    q.ε ≤ q.m ∧ q.m ≤ q.η
  /-- If `C_prep ≥ 2C_I`, then `C_I ε_in ≤ ε`. -/
  buffer : 2 * q.CI ≤ q.Cprep → q.CI * Y.input.d.η.toReal ≤ q.ε
  /-- On a common prefix with the same clock, metric, cap, labels and phases the running rows
  agree with the ones of any other selected datum. -/
  agreement : ∀ {P' : Choices p} {q' : Selected.Numbers} (Y' : Selected.Datum.{u} P' q') {r : ℝ},
    PrefixAgree Y.geometry.transported Y'.geometry.transported r → ∀ s ∈ Icc 0 r, ∀ i : Fin 3,
      runningRow Y.geometry.transported i s = runningRow Y'.geometry.transported i s

/-- The first conclusions of `st:a28-optical-prefix:main` for all selected data with `d_* ≤ d_ext`
and `m ≤ m_ext`. The two thresholds are chosen after the extension choices. -/
theorem exterior_outputs (A : Extension.Classical.Setup c) :
    ∃ d_ext ∈ Ioc (0:ℝ) 1, ∃ m_ext ∈ Ioc (0:ℝ) 1,
      ∀ {p : Initial.Annulus.Parameters A} {P : Choices p} {q : Selected.Numbers}
        (Y : Selected.Datum.{u} P q), q.d ≤ d_ext → q.m ≤ m_ext → ExteriorOutputs Y := by
  obtain ⟨k,hk⟩ := Optical.Lapse.reference_exterior A
  obtain ⟨d,hd,m,hm,H⟩ := Selected.reference_exterior.{u} k hk
  refine ⟨d,hd,m,hm,fun {p P q} Y h₁ h₂ => ?_⟩
  obtain ⟨hE,hw,-⟩ := H Y h₁ h₂
  have h : q.m ≤ 1 := h₂.trans hm.2
  exact {
    frame := (Y.normal_graph h).2.2.2.1
    exterior := hE
    lapse_path := hw
    gradient_path := Y.gradient_path
    normal_graph := ⟨h,Y.normal_graph h⟩
    sizes := Y.cap_size
    buffer := Y.cap_buffer
    agreement := fun Y' _ hA => Selected.row_agreement Y Y' hA }

end Curvature.Strategy.PrefixWaves
