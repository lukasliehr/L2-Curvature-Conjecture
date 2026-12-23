import Curvature.Optical.FixedFace.Ordinary.Agreement

/-!
# The derived signed fields on the slab

For `st:fd109-2:ordinary-data`. The trace free shears, `χ̲ = -χ-2k_P`, `μ = Bτ-ντ`, `B b` and the
derivatives of the screen tensors along L, B and the section directions agree with the slab
fields. In an orthonormal screen pair they are read as arrays of components.
-/

open Filter Function Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace.Charts

open AngularGeometry (one one_apply two two_apply)
open AngularGeometry.NormalSlab
open Bel (ChartPoint ChartSpace)
open Chart (Form)
open Projection
open Tensor (oneFormEquiv)
open scoped NormalFoliation

local notation "𝓐" => 𝓘(ℝ,ℝ × ChartSpace)
local notation "β₀" => Module.finBasis ℝ (ℝ × ChartSpace)

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K)

/-- The incoming null form `χ̲ = -χ-2k` on slice vectors. -/
def incomingForm (p : ChartPoint) : Form ChartSpace :=
  -C.nullForm p - (2:ℝ) • B.product.k p

/-- Actions on functions of the open slab are derivatives over the slab. -/
theorem _root_.Curvature.Optical.FixedFace.interior_act {g : ChartPoint → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Lapse.slab S)) {G : Interior B → ℝ} (hG : ∀ q, G q = g (slabPoint q))
    (q : Interior B) {Z : ChartPoint} {W : TangentField (ℝ × ChartSpace) (Interior B)}
    (hW : W q = Z) : act W G q = fderivWithin ℝ g (Lapse.slab S) (slabPoint q) Z := by
  rw [act,show G = fun q => g (slabPoint q) from funext hG,hW]
  exact interior_diff hg q Z

variable (q : Interior B) {f : Fin 2 → ChartSpace}
  (hf : ScreenPair (B.g (slabPoint q)) (V B C.U (slabPoint q)) f)

include hf in
/-- The signed tensors on a screen pair are the components of the slab tensors. -/
theorem fields_on_pair (i j : Fin 2) : letI := tangent_finite 𝓐 q
    Optical.bilinear (C.signed.chi q) ((0,f i) : ChartPoint) ((0,f j) : ChartPoint) =
      C.nullForm (slabPoint q) (f i) (f j) ∧
    Optical.bilinear (C.signed.kP q) ((0,f i) : ChartPoint) ((0,f j) : ChartPoint) =
      B.product.k (slabPoint q) (f i) (f j) ∧
    oneFormEquiv _ (C.signed.kappa q) ((0,f i) : ChartPoint) = C.kappa (slabPoint q) (f i) ∧
    oneFormEquiv _ (C.signed.v q) ((0,f i) : ChartPoint) = acceleration B (slabPoint q) (f i) ∧
    oneFormEquiv _ (C.signed.kappaBar q) ((0,f i) : ChartPoint) =
      C.kappaBar (slabPoint q) (f i) ∧
    oneFormEquiv _ (C.signed.zeta q) ((0,f i) : ChartPoint) = C.zeta (slabPoint q) (f i) := by
  letI := tangent_finite 𝓐 q
  have h (i) : C.screenPart (slabPoint q) ((0,f i) : ChartPoint) = f i := C.orth_fix (hf.normal i)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [signed_chi_apply,h,h]
  · rw [signed_kP_apply,h,h]
  · rw [signed_kappa_apply,h]
  · rw [signed_v_apply,h]
  · rw [signed_kappaBar_apply,h]
  · rw [signed_zeta_apply,h]

theorem chiHat_represents : C.Represents C.signed.chiHat fun p => two (C.shearHat p) :=
  fun q w => by
    letI := tangent_finite 𝓐 q
    have hF := (C.signed.phase.isForm_chiHat β₀).2 q (mem_univ q)
    let x (i : Fin 2) : (C.signed.screen.fibre q).plane :=
      ⟨_,(C.signed.screen.validAt (mem_univ q)).proj_mem (w i)⟩
    have hw : value (C.signed.chiHat q) w =
        Optical.bilinear (C.signed.chiHat q) (x 0).val (x 1).val := by
      refine (congrArg (fun F => value F w) hF.symm).trans ?_
      rw [C.signed.screen.projectForm_value,value_two]
      rfl
    have hx (i) : ((x i).val : ChartPoint) = (0,C.screenPart (slabPoint q) (w i)) :=
      C.signed_proj q (w i)
    have ho (i) : C.screenPart (slabPoint q) (x i).val = C.screenPart (slabPoint q) (w i) := by
      rw [hx i]
      exact C.orth_idem (slabPoint_mem q) _
    have hg : (C.signed.screen.fibre q).gamma (x 0) (x 1) = B.g (slabPoint q)
        (C.screenPart (slabPoint q) (w 0)) (C.screenPart (slabPoint q) (w 1)) := by
      change B.product.ambient.metric q (x 0).val (x 1).val = _
      rw [interior_metric,hx,hx,slice_metric]
    have ht : C.signed.screen.trace C.signed.chi q = C.tau (slabPoint q) := C.signed_tau q
    rw [hw]
    refine (C.signed.screen.traceFree_apply C.signed.dimension_four C.signed.chi (x 0) (x 1)).trans
      ?_
    rw [signed_chi_apply,ho,ho,hg,ht]
    rfl

theorem signed_mu : C.signed.mu q = C.mass (slabPoint q) := by
  change act C.signed.B C.signed.tau q - C.signed.nu q * C.signed.tau q = _
  rw [interior_act C.tau_smooth C.signed_tau q (C.signed_B q),signed_nu,signed_tau]
  rfl

theorem signed_Bb : act C.signed.B C.signed.b q = C.incomingLapse (slabPoint q) :=
  interior_act C.b_contDiff C.signed_b q (C.signed_B q)

end Curvature.Optical.FixedFace.Charts
