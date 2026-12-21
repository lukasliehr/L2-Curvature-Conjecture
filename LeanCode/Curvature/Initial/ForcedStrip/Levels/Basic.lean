import Curvature.Initial.ForcedStrip.Levels.Joint
import Curvature.Initial.PrefixLevels.Agreement
import Curvature.Initial.Structure.Variation.Basic

/-!
# Regular phase extensions at points of the closed strip

For Lemma 49.10 (`st:fe062-1:strip-level`) use the prescribed phase
on every interior open set. At a face we use any local smooth
extension with nonzero spatial differential. Uniqueness of the
within derivative on the strip identifies the jets at the face.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (field form)
open LocalLevels (Data normal lapse proj dP normalAction)

local notation "I" => 𝓘(ℝ,Ambient)
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {x : Ambient} {U : Set Ambient} {J : Set ℝ} {u : Ambient → ℝ}

namespace Levels

theorem model_du (u : Ambient → ℝ) (x v : Ambient) :
    mvfderiv I u x v = fderiv ℝ u x v := by
  rw [mvfderiv,mfderiv_eq_fderiv]
  rfl

theorem derivative_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : Ambient → E} (ho : IsOpen U) (hx : x ∈ U) (hs : x ∈ F.S w)
    (hd : DifferentiableAt ℝ a x) (he : EqOn a b (U ∩ F.S w)) :
    fderiv ℝ a x = fderivWithin ℝ b (F.S w) x := by
  have hh : a =ᶠ[𝓝[F.S w] x] b := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx)]
      with y hy hy' using he ⟨hy',hy⟩
  exact (hd.fderivWithin (F.unique w x hs)).symm.trans (hh.fderivWithin_eq_of_mem hs)

theorem data (h : S1 CL ε g k) (ho : IsOpen U) (hu : ContDiffOn ℝ ∞ u U)
    (hd : ∀ x ∈ U, fderiv ℝ u x ≠ 0) : Data (Local.ambient g) U u := by
  refine ⟨by simp,(Local.of_radius h.data).riemannian,ho,hu.contMDiffOn,?_⟩
  intro x hx he
  apply hd x hx
  ext v
  rw [← model_du,he,zero_apply,zero_apply]

/-- An open regular level function which agrees with the strip phase
on the entire overlap. The phase equation is not imposed off the strip. -/
structure Extension (F : Phase) (g : Field) (w : Sphere) (U : Set Ambient)
    (u : Ambient → ℝ) : Prop where
  data : Data (Local.ambient g) U u
  positive : ∀ x, (g x).PosDef
  agrees : EqOn u (fun y => F.u (y,w)) (U ∩ F.S w)

end Levels

namespace Datum
variable (H : Datum T CL ε g k F)
include H

theorem levels (ho : IsOpen U) (hu : U ⊆ F.inside w) :
    Data (Local.ambient g) U (fun y => F.u (y,w)) := by
  have hs : U ⊆ F.S w := fun y hy => (hu hy).1
  refine Levels.data H.ambient ho ((H.inverse.smooth_u w).mono hs) ?_
  intro y hy
  rw [← fderivWithin_of_mem_nhds (mem_of_superset (ho.mem_nhds hy) hs)]
  exact H.inverse.regular w y (hs hy)

theorem family (d : Direction w) (ho : IsOpen U) (hj : IsOpen J)
    (hu : ∀ t ∈ J, U ⊆ F.inside (d.arc t)) :
    LocalLevels.Variation.Family (Local.ambient g) U J
      (fun z => F.u (z.1,d.arc z.2)) := by
  refine ⟨by simp,(Local.of_radius H.ambient.data).riemannian,ho,hj,?_,
    fun t ht => (H.levels ho (hu t ht)).regular⟩
  exact (H.inverse.joint_u.along_arc d ho hj hu).contMDiffOn.comp
    (contMDiff_fst.prodMk_space contMDiff_snd).contMDiffOn (fun _ hz => hz)

theorem extension_at (hs : x ∈ F.S w) :
    ∃ (V : Set Ambient) (v : Ambient → ℝ), x ∈ V ∧ Levels.Extension F g w V v := by
  obtain ⟨O,v,ho,hx,hv,he⟩ := H.inverse.joint_u.restrict w x hs
  have hd : fderiv ℝ v x ≠ 0 := by
    rw [Levels.derivative_eq ho hx hs
      ((hv.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)) he]
    exact H.inverse.regular w x hs
  have hc := (hv.fderiv_of_isOpen ho (m := ∞) (by simp)).continuousOn
  let V := O ∩ fderiv ℝ v ⁻¹' ({0}ᶜ)
  have hopen : IsOpen V := hc.isOpen_inter_preimage ho isClosed_singleton.isOpen_compl
  refine ⟨V,v,⟨hx,hd⟩,Levels.data H.ambient hopen (hv.mono inter_subset_left)
    (fun _ hy => hy.2),H.ambient.data.positive,fun y hy => he ⟨hy.1.1,hy.2⟩⟩

end Datum

namespace Levels.Extension

variable (E : Extension F g w U u) (hx : x ∈ U) (hs : x ∈ F.S w)
    {f b : Ambient → ℝ}

include E hx hs

theorem differential (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U)
    (he : EqOn f b (U ∩ F.S w)) (v : Ambient) :
    mvfderiv I f x v = fderivWithin ℝ b (F.S w) x v := by
  rw [model_du,derivative_eq E.data.open_set hx hs
    (((contMDiffOn_iff_contDiffOn.mp hf).contDiffAt (E.data.open_set.mem_nhds hx)).differentiableAt
      (by simp)) he]

theorem grad_eq (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U)
    (he : EqOn f b (U ∩ F.S w)) :
    gradient I (Local.ambient g) f x = F.gradScalar g w b x := by
  apply E.data.metric.nondegenerate x
  ext v
  rw [E.data.metric.gradient_pairing,E.differential hx hs hf he]
  exact (F.scalar_musical E.positive w x v b).symm

theorem phase_grad :
    gradient I (Local.ambient g) u x = F.gradient g w x :=
  E.grad_eq hx hs E.data.smooth E.agrees

theorem lapse_eq : LocalLevels.lapse (Local.ambient g) u x = F.a g w x := by
  rw [LocalLevels.lapse,E.phase_grad hx hs]
  rfl

theorem normal_eq : LocalLevels.normal (Local.ambient g) u x = F.N g w x := by
  rw [LocalLevels.normal,E.lapse_eq hx hs,E.phase_grad hx hs]
  rfl

theorem proj_eq (v : Ambient) :
    proj (Local.ambient g) u x v = F.projection g w x v := by
  rw [LocalLevels.proj_apply,E.data.metric.symm,E.normal_eq hx hs]
  rfl

theorem dP_eq (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U)
    (he : EqOn f b (U ∩ F.S w)) :
    dP (Local.ambient g) u f x = F.dP g w b x := by
  rw [dP,E.grad_eq hx hs hf he,E.proj_eq hx hs]
  rfl

theorem normalAction_eq (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U)
    (he : EqOn f b (U ∩ F.S w)) :
    normalAction (Local.ambient g) u f x = F.nScalar g w b x := by
  rw [normalAction,act,E.normal_eq hx hs,E.differential hx hs hf he,F.nScalar_eq E.positive]

theorem q_eq : LocalLevels.q (Local.ambient g) u x = F.q g w x :=
  E.normalAction_eq hx hs E.data.smooth_lapse (fun _ hy => E.lapse_eq hy.1 hy.2)

end Levels.Extension
end Curvature.Initial.ForcedStrip
