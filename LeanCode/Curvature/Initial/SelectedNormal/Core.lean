import Curvature.Initial.SelectedCartesian
import Curvature.Initial.CoreAgreement.Covariant
import Curvature.Initial.ShellOuter.Basic

/-!
# Geometric derivative estimates on the open core

On the core the two covariant normal derivatives agree pointwise
with the actual strip derivatives. Restrict the strip norms only
after identifying the uncut derivatives.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedNormal
open Annulus (CutoffInput Parameters)
open Extension.Classical (Choices Setup)
open Angular (Sphere Space)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Γ grad form field)
open Sobolev (classicalGradient Gradient axis)
open PacketInput (H2real)
open DiagonalCaps (H1real)
open ForcedStrip (Low)
open Continuity (frame length dV)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false
open SelectedCartesian (firstLength secondLength second core outer FirstBounds)
open ForcedStrip (Datum Types Phase)

open SelectedCartesian (core_open)
open ForcedStrip.Norms (stripLp)
open CoreAgreement (Match)

variable {c : Choices} {S : Setup c} {p : Parameters S} {C Cm CL A : ℝ} {D : CutoffInput p}
    {u : Inversion.Seed} {τ : Types} {P : Phase}
local notation "ε" => D.d.η.toReal
variable {r : Bounds.Regular D.g u} {w : Sphere}
    (H : Datum τ CL D.d.η.toReal D.g D.k P) (m : Match D.g P r)

theorem split {f : Ambient → ℝ} (hf : Continuous f) {q : ℝ≥0∞} (hp : 1 ≤ q)
    {μ : Measure Ambient} (hc : 0 ≤ CL) (ha : 0 ≤ A)
    (hi : eLpNorm f q (μ.restrict core) ≤ ENNReal.ofReal (CL * ε))
    (ho : eLpNorm f q (μ.restrict coreᶜ) ≤ ENNReal.ofReal (A * ε)) :
    eLpNorm f q μ ≤ ENNReal.ofReal ((CL+A)*ε) := by
  have he : core.indicator f + coreᶜ.indicator f = f := by
    funext y
    by_cases hy : y ∈ core <;> simp [hy]
  have hu := core_open.measurableSet
  have hh := eLpNorm_add_le ((hf.aestronglyMeasurable (μ := μ)).indicator hu)
    (hf.aestronglyMeasurable.indicator hu.compl) hp
  rw [he,eLpNorm_indicator_eq_eLpNorm_restrict hu,
    eLpNorm_indicator_eq_eLpNorm_restrict hu.compl] at hh
  have hp' : 0 ≤ ε := ENNReal.toReal_nonneg
  rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  exact hh.trans (add_le_add hi ho)

include m in
theorem core_norm {f g : Ambient → ℝ} (he : EqOn f g core)
    (q : ℝ≥0∞) (w : Sphere) :
    eLpNorm f q ((dV D.g).restrict core) ≤ stripLp P D.g w q g := by
  have hh : f =ᵐ[(dV D.g).restrict core] g :=
    (ae_restrict_mem (μ := dV D.g) core_open.measurableSet).mono fun _ hx => he hx
  rw [eLpNorm_congr_ae hh]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono (fun _ hx => (m.inside w hx).1) le_rfl)

include H m in
theorem core_first (w : Sphere) {q : ℝ≥0∞} (hq : q = 2 ∨ q = 4) :
    eLpNorm (firstLength r.cartesian (r.N w)) q ((dV D.g).restrict core) ≤
      ENNReal.ofReal (CL*ε) := by
  refine (core_norm m (m.firstLength w) q w).trans ?_
  have hh := H.low.normal w
  unfold Low.normalSize at hh
  rcases hq with rfl|rfl
  · exact le_add_self.trans (le_self_add.trans (le_self_add.trans hh))
  exact le_add_self.trans (le_self_add.trans hh)

include H m in
theorem core_second (w : Sphere) :
    eLpNorm (secondLength r.cartesian (r.N w)) 2 ((dV D.g).restrict core) ≤
      ENNReal.ofReal (CL*ε) :=
  (core_norm m (m.secondLength w) 2 w).trans (le_add_self.trans (H.low.normal w))

include H in
theorem flat (ho : ShellOuter.Control r D.k C ε) (w : Sphere)
    (x : Ambient) (hx : 3/2 ≤ ‖x‖) : r.N w x = w.val := by
  obtain ⟨_,h⟩ := ho.phase
  let G : DiagonalCaps.Geometry :=
    ⟨3/2,by norm_num,D.g,u,D.smooth_metric.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2),D.positive,H.ambient.elliptic,
      r.smooth.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 4),fun z x => r.regular x z,
      fun x hx => (D.outer (by linarith)).1,fun z x hx => h.flat x hx z⟩
  exact G.N_exterior w hx

end Curvature.Initial.SelectedNormal
