import Curvature.Optical.Hodge.Setting.Lift

/-!
# Scalar and one-form restrictions

For `st:hodge:setting`(3), restrict the actual phase coefficients to
the transported chart. Smoothness uses a single spatial chart near a
point, including one-sided time representatives.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData
open Sharp (X)
open Tensor (oneFormEquiv)
open Coarea (ExtendsAt)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {z : ℝ × X} {ξ : OpenPartialHomeomorph M E}

local notation "D" => cylinder 0 s X
local notation "S" => 𝓘(ℝ,E)
local notation "W" => cylinder 0 s E

theorem scalar_chart (hξ : ξ ∈ maximalAtlas S ∞ M) (hz : z ∈ D)
    (hx : G.x z ∈ ξ.source) {f : ℝ × X → ℝ} {g : ℝ × E → ℝ}
    (hg : ExtendsAt ∞ W (G.P.ΦIn ξ z) g)
    (he : ∀ y ∈ D, G.x y ∈ ξ.source → f y = g (G.P.ΦIn ξ y)) (u : X) :
    fderiv ℝ (fun y => f (z.1,y)) z.2 u =
      fderivWithin ℝ g W (G.P.ΦIn ξ z) (G.P.ZIn ξ z u) := by
  have hc : f =ᶠ[𝓝[D] z] g ∘ G.P.ΦIn ξ := by
    filter_upwards [G.P.near (G.on_face hz) hx] with y hy using he y hy.1.1 hy.2
  have hd := (hg.regular (G.P.maps ξ hz)).differentiableWithinAt (by simp)
  have hΦ := (G.P.along hξ (G.on_face hz) hx).df
  have hf := (hd.comp z hΦ (G.P.maps ξ)).congr_of_eventuallyEq hc (he z hz hx)
  rw [(slice_fderiv hz.1 hf).fderiv,hc.fderivWithin_eq (hc.eq_of_nhdsWithin hz),
    fderivWithin_comp z hd hΦ (G.P.maps ξ) (unique G.d.lt z hz)]
  rfl

theorem kappa_chart (hξ : ξ ∈ maximalAtlas S ∞ M) (hz : z ∈ D)
    (hx : G.x z ∈ ξ.source) (u : X) :
    oneFormEquiv X (G.kappa z) u =
      G.d.kappaIn ξ (G.P.ΦIn ξ z) (G.P.ZIn ξ z u) := by
  rw [kappa,LinearEquiv.apply_symm_apply,LinearMap.comp_apply,
    G.d.k_coordinates hξ (G.mem hz).1 hx,G.d.kappaIn_apply,G.proj_Z hξ hz hx,
    G.P.ZIn_apply hξ (G.on_face hz) hx,Transported.ΦIn,G.d.VIn_eq hξ (G.mem hz) hx]
  rfl

theorem v_chart (hξ : ξ ∈ maximalAtlas S ∞ M) (hz : z ∈ D)
    (hx : G.x z ∈ ξ.source) (u : X) :
    oneFormEquiv X (G.v z) u = G.d.vIn ξ (G.P.ΦIn ξ z) (G.P.ZIn ξ z u) := by
  rw [v,dP,BroadFace.Chart.dP_apply,vIn,dPIn,ContinuousLinearMap.comp_apply,G.proj_Z hξ hz hx]
  exact G.scalar_chart hξ hz hx (f := Real.log ∘ G.n) (g := Real.log ∘ G.d.ambient.lapseIn ξ)
    (G.d.log_n_ext hξ (G.mem hz) hx)
    (fun y _ hy => congrArg Real.log (G.d.lapseIn_eq (p := G.Φ y) hy).symm) u

theorem kappaBar_chart (hξ : ξ ∈ maximalAtlas S ∞ M) (hz : z ∈ D)
    (hx : G.x z ∈ ξ.source) (u : X) :
    oneFormEquiv X (G.kappaBar z) u = G.d.kappaBarIn ξ (G.P.ΦIn ξ z) (G.P.ZIn ξ z u) := by
  rw [kappaBar,Pi.sub_apply,map_sub,LinearMap.sub_apply,G.kappa_chart hξ hz hx,G.v_chart hξ hz hx]
  rfl

theorem zeta_chart (hξ : ξ ∈ maximalAtlas S ∞ M) (hz : z ∈ D)
    (hx : G.x z ∈ ξ.source) (u : X) :
    oneFormEquiv X (G.zeta z) u = G.d.zetaIn ξ (G.P.ΦIn ξ z) (G.P.ZIn ξ z u) := by
  rw [zeta,Pi.add_apply,map_add,LinearMap.add_apply,G.kappa_chart hξ hz hx,
    dP,BroadFace.Chart.dP_apply,zetaIn,Pi.add_apply,add_apply,
    dPIn,ContinuousLinearMap.comp_apply,G.proj_Z hξ hz hx]
  exact congrArg (_ + ·) (G.scalar_chart hξ hz hx (f := Real.log ∘ G.b)
    (g := Real.log ∘ G.d.bIn ξ) (G.d.log_b_ext hξ (G.mem hz) hx)
    (fun y hy hy' => congrArg Real.log (G.d.bIn_eq hξ (G.mem hy) hy').symm) u)

theorem zeta_lift (hz : z ∈ D) (u : X) :
    oneFormEquiv _ (G.d.zeta (G.Φ z) (G.mem hz)) (G.lift hz u).val = oneFormEquiv X (G.zeta z) u := by
  have hx := mem_chart_source E (G.x z)
  have hξ := chart_mem_maximalAtlas (I := S) (n := ∞) (G.x z)
  erw [G.d.zeta_coordinates hξ (G.mem hz) hx,G.lift_coordinates hξ hz hx,G.zeta_chart hξ hz hx]
  rfl

theorem kappa_lift (hz : z ∈ D) (u : X) :
    oneFormEquiv _ (G.d.kappa (G.Φ z) (G.mem hz)) (G.lift hz u).val =
      oneFormEquiv X (G.kappa z) u := by
  have hx := mem_chart_source E (G.x z)
  have hξ := chart_mem_maximalAtlas (I := S) (n := ∞) (G.x z)
  erw [G.d.kappa_coordinates hξ (G.mem hz) hx,G.lift_coordinates hξ hz hx,G.kappa_chart hξ hz hx]
  rfl

theorem kappaBar_lift (hz : z ∈ D) (u : X) :
    oneFormEquiv _ (G.d.kappaBar (G.Φ z) (G.mem hz)) (G.lift hz u).val =
      oneFormEquiv X (G.kappaBar z) u := by
  have hx := mem_chart_source E (G.x z)
  have hξ := chart_mem_maximalAtlas (I := S) (n := ∞) (G.x z)
  erw [G.d.kappaBar_coordinates hξ (G.mem hz) hx,G.lift_coordinates hξ hz hx,G.kappaBar_chart hξ hz hx]
  rfl

theorem restrict_ext {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hξ : ξ ∈ maximalAtlas S ∞ M) (hz : z ∈ D) (hx : G.x z ∈ ξ.source)
    {f : ℝ × X → V} {g : ℝ × E → V} (hg : ExtendsAt ∞ W (G.P.ΦIn ξ z) g)
    (he : ∀ y ∈ D, G.x y ∈ ξ.source → f y = g (G.P.ΦIn ξ y)) : ExtendsAt ∞ D z f := by
  have h := hg.comp (G.P.smooth_ΦIn hξ (G.on_face hz) hx) hz (G.P.maps ξ)
  refine ExtendsAt.germ_iff.mpr ((ExtendsAt.germ_iff.mp h).congr ?_)
  filter_upwards [G.P.near (G.on_face hz) hx] with y hy
  exact (he y hy.1.1 hy.2).symm

theorem tau_ext (hz : z ∈ D) : ExtendsAt ∞ D z G.τ := by
  have hx := mem_chart_source E (G.x z)
  have hξ := chart_mem_maximalAtlas (I := S) (n := ∞) (G.x z)
  exact G.restrict_ext hξ hz hx (G.d.tauIn_ext hξ (G.mem hz) hx)
    (fun _ hw hw' => (G.tau_lift hw).trans (G.d.tau_coordinates hξ (G.mem hw) hw'))

theorem defect_ext (hz : z ∈ D) : ExtendsAt ∞ D z G.defect := by
  have hx := mem_chart_source E (G.x z)
  have hξ := chart_mem_maximalAtlas (I := S) (n := ∞) (G.x z)
  exact G.restrict_ext hξ hz hx (G.d.dIn_ext hξ (G.mem hz) hx)
    (fun _ hw hw' => G.d.d_coordinates hξ (G.mem hw) hw')

theorem one_ext (hξ : ξ ∈ maximalAtlas S ∞ M) (hz : z ∈ D) (hx : G.x z ∈ ξ.source)
    {F : Sharp.Frame.SlabField 0 1} {A : ℝ × E → (ℝ × E) →L[ℝ] ℝ}
    (hA : ExtendsAt ∞ W (G.P.ΦIn ξ z) A)
    (he : ∀ y ∈ D, G.x y ∈ ξ.source → ∀ u : X,
      oneFormEquiv X (F y) u = A (G.P.ΦIn ξ y) (G.P.ZIn ξ y u))
    (i : Fin 0 → Fin 2) (j : Fin 1 → Fin 2) :
    ExtendsAt ∞ D z (fun y => Tensor.components Sharp.Frame.basis 0 1 (F y) (i,j)) := by
  let v := Sharp.Frame.basis (j 0)
  have hc := (hA.comp (G.P.smooth_ΦIn hξ (G.on_face hz) hx) hz (G.P.maps ξ)).clm_comp
    (G.P.smooth_ZIn hξ (G.on_face hz) hx) hz
  have hh := hc.smooth_comp (u := fun L : X →L[ℝ] ℝ => L v) hz
    (contDiff_id.clm_apply contDiff_const)
  refine ExtendsAt.germ_iff.mpr ((ExtendsAt.germ_iff.mp hh).congr ?_)
  filter_upwards [G.P.near (G.on_face hz) hx] with y hy
  rw [Tensor.oneForm_component]
  exact (he y hy.1.1 hy.2 v).symm

theorem zeta_ext (hz : z ∈ D) (i : Fin 0 → Fin 2) (j : Fin 1 → Fin 2) :
    ExtendsAt ∞ D z (fun y => Tensor.components Sharp.Frame.basis 0 1 (G.zeta y) (i,j)) := by
  have hx := mem_chart_source E (G.x z)
  have hξ := chart_mem_maximalAtlas (I := S) (n := ∞) (G.x z)
  exact G.one_ext hξ hz hx (G.d.zetaIn_ext hξ (G.mem hz) hx)
    (fun _ hw hw' => G.zeta_chart hξ hw hw') i j

theorem kappaBar_ext (hz : z ∈ D) (i : Fin 0 → Fin 2) (j : Fin 1 → Fin 2) :
    ExtendsAt ∞ D z (fun y => Tensor.components Sharp.Frame.basis 0 1 (G.kappaBar y) (i,j)) := by
  have hx := mem_chart_source E (G.x z)
  have hξ := chart_mem_maximalAtlas (I := S) (n := ∞) (G.x z)
  exact G.one_ext hξ hz hx (G.d.kappaBarIn_ext hξ (G.mem hz) hx)
    (fun _ hw hw' => G.kappaBar_chart hξ hw hw') i j

theorem zeta_smooth : Sharp.Frame.Smooth s G.zeta :=
  fun i j _ hz => (G.zeta_ext hz i j).regular hz

theorem kappaBar_smooth : Sharp.Frame.Smooth s G.kappaBar :=
  fun i j _ hz => (G.kappaBar_ext hz i j).regular hz

end Curvature.Optical.Hodge.Geometry
