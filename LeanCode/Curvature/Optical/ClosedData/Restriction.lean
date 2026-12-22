import Curvature.Optical.ClosedData.Torsion
import Curvature.Optical.Negative

/-!
# Agreement of the closed fields with the normal optical datum

Definition `st:x3-098:closed-optical-data`. Compare the actual projected
tensor extensions on every ambient argument. For scalar derivatives use
the inclusion of the time slice and the spatiality of the projection.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation Atlas
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M) {q : times a c × M}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)

set_option backward.isDefEq.respectTransparency false

theorem metric_interior (q : times a c × M) (u v : TangentSpace A q) :
    d.metric (includeInterior q) u v = d.ambient.metric q u v := by
  rw [metric_apply,d.ambient.metric_apply]
  rfl

theorem proj_interior (hq : includeInterior q ∈ d.Ω) (v : TangentSpace A q) :
    (d.screen (includeInterior q) (d.interior_mem hq)).proj v =
      (d.interior.screen.fibre q).proj v := by
  have ht := d.T_interior q
  have hv := d.V_interior hq
  have h₁ : d.flat (includeInterior q) (d.interior_mem hq) (d.T (includeInterior q)) v =
      d.ambient.metric q (d.ambient.T q) v := by
    rw [ht]
    exact d.metric_interior q _ _
  have h₂ : d.flat (includeInterior q) (d.interior_mem hq) (d.V (includeInterior q)) v =
      d.ambient.metric q (d.interior.V q) v := by
    rw [hv]
    exact d.metric_interior q _ _
  rw [Screen.proj_apply,Screen.proj_apply,screen]
  dsimp only
  erw [h₁,h₂,ht,hv]
  rfl

private theorem pair_ext {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {F G : Tensor V 0 2}
    (h : ∀ u v, bilinear F u v = bilinear G u v) : F = G :=
  Optical.ext fun X => by rw [value_two,value_two,h]

theorem second_interior (f : Vector d) (hq : includeInterior q ∈ d.Ω) :
    d.second f (includeInterior q) (d.interior_mem hq) = d.interior.screen.second f.Y q := by
  letI := tangent_finite S q.2
  letI := tangent_finite A q
  apply pair_ext (V := TangentSpace A q)
  intro u v
  refine (d.second_apply f (d.interior_mem hq) u v).trans
    (Eq.trans ?_ (d.interior.screen.second_apply f.Y q u v).symm)
  erw [d.proj_interior hq,d.proj_interior hq,f.derivative_interior hq,d.metric_interior]

theorem chi_interior (hq : includeInterior q ∈ d.Ω) :
    d.chi (includeInterior q) (d.interior_mem hq) = d.interior.chi q :=
  d.second_interior d.outgoing hq

theorem chiBar_interior (hq : includeInterior q ∈ d.Ω) :
    d.chiBar (includeInterior q) (d.interior_mem hq) = d.interior.chiBar q :=
  d.second_interior d.incoming hq

theorem kP_interior (hq : includeInterior q ∈ d.Ω) :
    d.kP (includeInterior q) (d.interior_mem hq) = d.interior.kP q := by
  rw [kP,d.second_interior d.timeVector hq]
  rfl

theorem kappa_interior (hq : includeInterior q ∈ d.Ω) :
    d.kappa (includeInterior q) (d.interior_mem hq) = d.interior.kappa q := by
  apply (oneFormEquiv (TangentSpace A q)).injective
  apply LinearMap.ext
  intro v
  rw [Negative.kappa,Pi.neg_apply,map_neg,LinearMap.neg_apply,d.interior.screen.lower_apply]
  have he := LinearEquiv.apply_symm_apply (oneFormEquiv (Tangent E (includeInterior q)))
    (-((d.metric (includeInterior q) (d.timeVector.derivative (includeInterior q)
      (d.V (includeInterior q)))).comp (d.screen (includeInterior q) (d.interior_mem hq)).proj))
  refine (DFunLike.congr_fun he v).trans ?_
  erw [LinearMap.neg_apply,LinearMap.comp_apply,d.proj_interior hq,d.V_interior hq,
    d.timeVector.derivative_interior hq,d.metric_interior]
  rfl

theorem spatial_interior (hq : includeInterior q ∈ d.Ω)
    {F : ℝ × M → ℝ} {f : times a c × M → ℝ}
    (he : ∀ r, includeInterior r ∈ d.Ω → F (includeInterior r) = f r)
    (hf : MDifferentiableAt A 𝓘(ℝ,ℝ) f q) (v : TangentSpace A q) (hv : (v : ℝ × E).1 = 0) :
    mvfderiv S (fun x => F (q.1,x)) q.2 (v : ℝ × E).2 = mvfderiv A f q v := by
  have hh : (fun x => F (q.1,x)) =ᶠ[𝓝 q.2] f ∘ (fun y => (q.1,y)) := by
    have hc := (leaf_smooth (E := E) (M := M) q.1).continuous
    filter_upwards [(d.interior.isOpen.preimage hc).mem_nhds hq] with y hy using he _ hy
  have H := hh.mfderiv_eq (I := S) (I' := 𝓘(ℝ,ℝ))
  rw [mfderiv_comp _ hf ((leaf_smooth q.1).mdifferentiable (by simp) q.2)] at H
  have hv' : mfderiv S A (fun x => (q.1,x)) q.2 (v : ℝ × E).2 = v :=
    (leaf_deriv _ _ _).trans (Prod.ext hv.symm rfl)
  exact (DFunLike.congr_fun H (v : ℝ × E).2).trans (congrArg (mvfderiv A f q) hv')

theorem dP_interior (hq : includeInterior q ∈ d.Ω) {F : ℝ × M → ℝ} {f : times a c × M → ℝ}
    (he : ∀ r, includeInterior r ∈ d.Ω → F (includeInterior r) = f r)
    (hf : MDifferentiableAt A 𝓘(ℝ,ℝ) f q) :
    d.dP F (includeInterior q) (d.interior_mem hq) = d.interior.screen.dP f q := by
  apply (oneFormEquiv _).injective
  apply LinearMap.ext
  intro u
  erw [dP_apply,d.proj_interior hq,d.interior.screen.dP_apply]
  apply d.spatial_interior hq he hf
  exact (Phase.horizontal_iff _ _ _).mp ((d.interior.screen.validAt hq).proj_mem u).1

theorem v_interior (hq : includeInterior q ∈ d.Ω) :
    d.v (includeInterior q) (d.interior_mem hq) = d.interior.v q :=
  d.dP_interior hq (fun _ _ => rfl)
    ((Negative.smooth_log_lapse d.ambient).mdifferentiable (by simp) q)

theorem b_interior (hq : includeInterior q ∈ d.Ω) :
    d.b (includeInterior q) = d.interior.b q := by
  rw [b,d.TU_interior hq,d.interior.b_eq]

theorem logB_interior (hq : includeInterior q ∈ d.Ω) :
    d.logB (includeInterior q) (d.interior_mem hq) =
      d.interior.screen.dP (Real.log ∘ d.interior.b) q :=
  d.dP_interior hq (fun _ h => congrArg Real.log (d.b_interior h))
    ((d.interior.smooth_log_b.contMDiffAt (d.interior.isOpen.mem_nhds hq)).mdifferentiableAt
      (by simp))

theorem kappaBar_interior (hq : includeInterior q ∈ d.Ω) :
    d.kappaBar (includeInterior q) (d.interior_mem hq) = d.interior.kappaBar q := by
  rw [kappaBar,d.kappa_interior hq,d.v_interior hq]
  rfl

theorem zeta_interior (hq : includeInterior q ∈ d.Ω) :
    d.zeta (includeInterior q) (d.interior_mem hq) = d.interior.zeta q := by
  rw [zeta,d.kappa_interior hq,d.logB_interior hq]
  rfl

theorem d_interior (hq : includeInterior q ∈ d.Ω) :
    d.defect (includeInterior q) = d.interior.d q := by
  have h := d.spatial_interior hq (F := Real.log ∘ d.ambient.n)
    (f := Real.log ∘ d.ambient.lapseValue) (fun _ _ => rfl)
    ((Negative.smooth_log_lapse d.ambient).mdifferentiable (by simp) q)
    (d.interior.V q) (d.interior.phase.horizontal_N q)
  rw [d.interior.d_eq,d.interior.delta_eq,defect,Pi.sub_apply,delta,ClosedData.q,
    d.V_interior hq,d.k_interior (p := includeInterior q) q.1.property]
  exact congrArg (_ - ·) h

end Curvature.Optical.ClosedData
