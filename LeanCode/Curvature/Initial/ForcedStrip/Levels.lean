import Curvature.Initial.ForcedStrip.Levels.Equation
import Curvature.Initial.ForcedStrip.Levels.Connection
import Curvature.Initial.Structure.Variation.Gradient

/-!
# Regular level data on the angular strip

Lemma 49.10 (`st:fe062-1:strip-level`). Use `Datum.levels` on any
interior open subset, with `Datum.level_phase` for the hypothesis
of `LocalLevels.Data.lapse_equation`. The open level identities
therefore apply in the original metric with the same second form.
`Levels.Extension` identifies the regular and strip fields, the
induced connection, and both scalar Hessians. In particular
`Datum.tangent_connection` and the scalar and normal identities
hold up to both closed faces. Only the open identities and
smoothness of the angular families are used to vary the equation.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (field form)
open LocalLevels.Variation (space_derivative)

local notation "I" => 𝓘(ℝ,Ambient)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {x : Ambient} {U : Set Ambient} {J : Set ℝ}

theorem Phase.open_level (F : Phase) (hu : U ⊆ F.inside w) (s : ℝ) :
    LocalLevels.level U (fun y => F.u (y,w)) s = U ∩ F.P w s := by
  ext y
  exact ⟨fun h => ⟨h.1,(hu h.1).1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

namespace Datum
variable (H : Datum T CL ε g k F)
include H

theorem level_tensor (U : Set Ambient) :
    Tensor.RegularOn (finBasis ℝ Ambient) ∞ (Tensor.ofFormField (Local.ambient k)) U ∧
    ∀ x ∈ U, ∀ v z : Ambient, form (k x) v z = form (k x) z v :=
  ⟨Optical.regular_mono (PrefixLevels.k_regular (Local.of_radius H.ambient.data)) (subset_univ _),
    fun x _ => RicciCoordinates.form_symm (H.ambient.data.symm x)⟩

variable (d : Direction w) (ho : IsOpen U) (hj : IsOpen J)
    (hu : ∀ t ∈ J, U ⊆ F.inside (d.arc t)) {b : Ambient × ℝ → ℝ}

omit H in
include ho hj hu in
theorem space_derivative_within {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Ambient × ℝ → E} (hv : ContDiffOn ℝ ∞ v (U ×ˢ J)) :
    ContDiffOn ℝ ∞ (fun z : Ambient × ℝ =>
      fderivWithin ℝ (fun y => v (y,z.2)) (F.S (d.arc z.2)) z.1) (U ×ˢ J) := by
  refine (space_derivative (ho.prod hj) hv).congr ?_
  intro z hz
  exact fderivWithin_of_mem_nhds (mem_of_superset (ho.mem_nhds hz.1)
    (fun _ hy => (hu _ hz.2 hy).1))

include ho hj hu

theorem smooth_hessian (hb : ContDiffOn ℝ ∞ b (U ×ˢ J)) :
    ContDiffOn ℝ ∞ (fun z : Ambient × ℝ =>
      F.hessian g (d.arc z.2) (fun y => b (y,z.2)) z.1) (U ×ˢ J) := by
  have hi := (H.ambient.joint_inverse F).along_arc d ho hj hu
  have hg := (H.ambient.joint_form F).along_arc d ho hj hu
  have hΓ := (H.ambient.joint_connection F).along_arc d ho hj hu
  have hv : ContDiffOn ℝ ∞ (fun z : Ambient × ℝ =>
      F.gradScalar g (d.arc z.2) (fun y => b (y,z.2)) z.1) (U ×ˢ J) :=
    hi.clm_apply (space_derivative_within d ho hj hu hb)
  have hc := (Chart.flipOp (E := Ambient) (F := Ambient)).contDiff.comp_contDiffOn hΓ
  exact hg.clm_comp ((space_derivative_within d ho hj hu hv).add (hc.clm_apply hv))

theorem smooth_laplaceP (hb : ContDiffOn ℝ ∞ b (U ×ˢ J)) :
    ContDiffOn ℝ ∞ (fun z : Ambient × ℝ =>
      F.laplaceP g (d.arc z.2) (fun y => b (y,z.2)) z.1) (U ×ˢ J) := by
  have hn := (H.inverse.joint_N H.ambient).along_arc d ho hj hu
  have hm := (H.inverse.joint_H H.ambient).along_arc d ho hj hu
  have hh := H.smooth_hessian d ho hj hu hb
  have hl := (Chart.traceL (E := Ambient)).contDiff.comp_contDiffOn
    (((H.ambient.joint_inverse F).along_arc d ho hj hu).clm_comp hh)
  have ha := (space_derivative_within d ho hj hu hb).clm_apply hn
  refine ((hl.sub ((hh.clm_apply hn).clm_apply hn)).sub (hm.mul ha)).congr ?_
  intro z hz
  let E := H.open_extension ho (hu z.2 hz.2)
  let f := fun y => b (y,z.2)
  have hf : ContDiffOn ℝ ∞ f U :=
    hb.comp (contDiffOn_id.prodMk contDiffOn_const) (fun y hy => ⟨hy,hz.2⟩)
  have hp := E.laplaceP_eq H.inverse (s := F.u (z.1,d.arc z.2))
    ⟨z.1,hz.1,rfl⟩ (hu z.2 hz.2 hz.1).1 hf.contMDiffOn (b := f) (fun _ _ => rfl)
  rw [F.nScalar_eq H.ambient.data.positive] at hp
  exact hp

omit ho hj hu in
theorem regular_family (hx : x ∈ F.inside w) :
    ∃ r : ℝ, 0 < r ∧
      (∀ t ∈ Ioo (-r) r, Metric.ball x r ⊆ F.inside (d.arc t)) ∧
      LocalLevels.Variation.Family (Local.ambient g) (Metric.ball x r) (Ioo (-r) r)
        (fun z => F.u (z.1,d.arc z.2)) ∧
      ∀ b : Ambient × ℝ → ℝ, ContDiffOn ℝ ∞ b (Metric.ball x r ×ˢ Ioo (-r) r) →
        ContDiffOn ℝ ∞ (fun z : Ambient × ℝ =>
          F.laplaceP g (d.arc z.2) (fun y => b (y,z.2)) z.1) (Metric.ball x r ×ˢ Ioo (-r) r) := by
  obtain ⟨r,hr,h⟩ := H.common_region d hx
  exact ⟨r,hr,h,H.family d Metric.isOpen_ball isOpen_Ioo h,
    fun _ hb => H.smooth_laplaceP d Metric.isOpen_ball isOpen_Ioo h hb⟩

end Datum
end Curvature.Initial.ForcedStrip
