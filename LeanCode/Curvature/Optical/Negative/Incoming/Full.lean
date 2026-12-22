import Curvature.Optical.Negative.Incoming.Connection
import Curvature.Optical.Negative.Incoming.Curvature

/-!
# Incoming commutator before projection

Lemma 75.42 (`st:fd109-2:incoming-full`). The smooth tensor equality
is proved with the mixed curvature term. Its value for any orientation
is then expressed by the signed pair ρ and ϛ and the matching area form.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Negative
open NormalFoliation
open Tensor (oneFormEquiv)

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) {p : I × M} (b : Basis ι ℝ (ℝ × E))

local notation "A" => 𝓘(ℝ,ℝ × E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def torsionGradient := f.screen.screenDerivative b f.zeta

def torsionSquare := f.screen.outer f.zeta f.zeta

def incomingProduct := f.screen.orderedProduct f.chiBar f.chi

theorem isForm_torsionGradient : f.screen.IsForm b (f.torsionGradient b) :=
  f.screen.isForm_screenDerivative (f.isForm_zeta b)

theorem isForm_torsionSquare : f.screen.IsForm b f.torsionSquare :=
  f.screen.isForm_outer (f.isForm_zeta b) (f.isForm_zeta b)

theorem isForm_incomingProduct : f.screen.IsForm b f.incomingProduct :=
  f.screen.isForm_orderedProduct (f.isForm_chiBar b) (f.phase.isForm_chi b)

theorem incoming_apply (hp : p ∈ O) (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.screen.derivative b f.B f.chi p) x y =
      f.nu p * bilinear (f.chi p) x y +
        2 * (bilinear (f.torsionGradient b p) x y + bilinear (f.torsionSquare p) x y) -
        bilinear (f.incomingProduct p) x y + bilinear (f.incomingCurvature p) x y := by
  letI := tangent_finite A p
  obtain ⟨W,ho,hw,X,Y,hp',hX,hY,hx,hy⟩ := f.screen.local_pair hp x y
  have hc := congrArg (fun z => a.metric p z (Y p))
    (a.smooth.mixed_eq_commutator ho (f.phase.smooth_Lbar.mono hw) hX.1 (f.phase.smooth_L.mono hw) hp')
  rw [← a.smooth.lower_mixed, map_sub, sub_apply, map_sub, sub_apply, f.incoming_first b hp' hX hY,
    f.incoming_second b hp' hX hY, f.incoming_bracket hp' hX hY, hx, hy] at hc
  rw [torsionGradient, torsionSquare, incomingProduct, f.screen.outer_apply,
    f.incomingCurvature_apply]
  linarith only [hc]

theorem incoming_full (hp : p ∈ O) :
    f.screen.derivative b f.B f.chi p =
      f.nu p • f.chi p + (2 : ℝ) • (f.torsionGradient b p + f.torsionSquare p) -
        f.incomingProduct p + f.incomingCurvature p := by
  letI := tangent_finite A p
  have hD := f.screen.isForm_derivative f.phase.smooth_Lbar (f.phase.isForm_chi b)
  apply Optical.ext
  intro v
  have h := f.incoming_apply b hp ((f.screen.validAt hp).project (v 0))
    ((f.screen.validAt hp).project (v 1))
  rw [Screen.Valid.project_coe, Screen.Valid.project_coe,
    f.screen.two_project hD hp, f.screen.two_project (f.phase.isForm_chi b) hp,
    f.screen.two_project (f.isForm_torsionGradient b) hp,
    f.screen.two_project (f.isForm_torsionSquare b) hp,
    f.screen.two_project (f.isForm_incomingProduct b) hp,
    f.screen.two_project (f.isForm_incomingCurvature b) hp] at h
  simp only [value, map_add, map_sub, map_smul, smul_eq_mul]
  simp only [← value_two] at h
  exact h

theorem incoming_oriented (hp : p ∈ O) (o : Orientation ℝ (TangentSpace A p) Slot)
    {e : Basis (Fin 2) ℝ (f.screen.fibre p).plane}
    (he : Observer.OrthoFrame (f.screen.fibre p).gamma e) (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.screen.derivative b f.B f.chi p) x y =
      f.nu p * bilinear (f.chi p) x y +
        2 * (bilinear (f.torsionGradient b p) x y +
          oneFormEquiv _ (f.zeta p) x.val * oneFormEquiv _ (f.zeta p) y.val) -
        (∑ i, bilinear (f.chiBar p) x (e i) * bilinear (f.chi p) (e i) y) +
        (f.rho p * (f.screen.fibre p).gamma x y -
          f.sigma p o * Contraction.area (f.screen.fibre p) o x y) := by
  letI := tangent_finite A p
  rw [f.incoming_apply b hp, torsionSquare, incomingProduct, f.screen.outer_apply,
    f.screen.orderedProduct_sum hp _ _ he, f.incomingCurvature_oriented hp o]

end Curvature.Optical.Negative
