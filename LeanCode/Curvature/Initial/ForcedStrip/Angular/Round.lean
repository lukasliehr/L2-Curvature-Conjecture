import Curvature.Initial.ForcedStrip.Angular.Basic
import Curvature.Initial.ForcedStrip.Angular.Jet
import Curvature.Initial.AngularChain

/-!
# Round interpretation of the great-circle variations

Definition 49.7 (`st:initial-angular:variations`). The second derivative
of the circle supplies the connection correction in the angular
Hessian of Lemma 49.4, for arbitrary Cartesian target spaces.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form form_symm field)

open Manifold
open scoped Manifold

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {w : Sphere}
    {F : Phase} {x : Ambient}

theorem Jet.chain {f : ℝ → E} {u v z : E} (hf : Jet f u v z)
    {A : E → G} (hA : ContDiffAt ℝ ∞ A u) :
    Jet (fun s => A (f s)) (A u) (fderiv ℝ A u v)
      (fderiv ℝ (fderiv ℝ A) u v v + fderiv ℝ A u z) := by
  obtain rfl := hf.value.symm
  have hd := (hA.differentiableAt (by simp)).hasFDerivAt
  have hd' := ((hA.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨hA.comp 0 hf.smooth,rfl,hd.comp_hasDerivAt 0 hf.first,?_⟩
  have hh := (hd'.comp_hasDerivAt 0 hf.first).clm_apply hf.second
  rw [hf.first.deriv] at hh
  refine hh.congr_of_eventuallyEq ?_
  have he := (hA.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)
  filter_upwards [hf.local_diff,hf.first.continuousAt.eventually he] with s hs hAs
  exact ((hAs.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _ hs.hasDerivAt).deriv

namespace Direction

variable (d : Direction w)

def tangentVector : Angular.planeAt w :=
  ⟨d.e,by rw [Angular.planeAt_eq,Submodule.mem_orthogonal_singleton_iff_inner_right]; exact d.tangent⟩

theorem arc_jet : Jet (fun t => (d.arc t).val) w.val d.e (-w.val) := by
  have hd := Angular.greatCircle_hasDerivAt w d.e d.unit d.tangent
  refine ⟨d.arc_smooth.contDiffAt,by rw [d.arc_zero],?_,?_⟩
  · simpa only [Real.sin_zero,Real.cos_zero,neg_zero,zero_smul,one_smul,zero_add] using! hd 0
  · have he : deriv (fun t => (d.arc t).val) =
        (fun t => -Real.sin t • w.val + Real.cos t • d.e) := funext fun t => (hd t).deriv
    rw [he]
    simpa using! ((Real.hasDerivAt_sin 0).neg.smul_const w.val).add
      ((Real.hasDerivAt_cos 0).smul_const d.e)

theorem round_jet {z : Sphere → E} (hz : ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ z w) :
    Jet (fun t => z (d.arc t)) (z w) (AngularChain.d z w d.tangentVector)
      (AngularChain.H z w d.tangentVector d.tangentVector) := by
  have hj := d.arc_jet.chain (AngularChain.extension hz)
  have he : (fun t => (z ∘ Coercivity.radial) (d.arc t).val) = fun t => z (d.arc t) := by
    funext t
    rw [Function.comp_apply,Coercivity.radial_unit]
  rw [he,show (z ∘ Coercivity.radial) w.val = z w by simp,map_neg,← sub_eq_add_neg] at hj
  unfold AngularChain.H
  rw [Coercivity.symbol_apply,real_inner_self_eq_norm_sq,
    show ‖d.tangentVector.val‖ = 1 from d.unit,one_pow,one_smul]
  exact hj

end Direction

theorem Phase.round_variations (F : Phase) (d : Direction w) {A : Sphere → Ambient → E}
    (h : S2 F) (hA : JointRegular F A) (hx : x ∈ F.inside w) :
    F.variation w d A 1 x = AngularChain.d (fun z => A z x) w d.tangentVector ∧
    F.variation w d A 2 x =
      AngularChain.H (fun z => A z x) w d.tangentVector d.tangentVector := by
  obtain ⟨O,u,ho,hxO,hu,he⟩ := hA w x hx.1
  let L : Sphere → Ambient × Ambient := fun z => (x,z.val)
  have hc : ContMDiff (𝓡 2) 𝓘(ℝ,Ambient × Ambient) ∞ L :=
    contMDiff_const.prodMk_space (contMDiff_coe_sphere (n := 2))
  have hs : ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ (fun z => A z x) w := by
    refine (((hu.contDiffAt (ho.mem_nhds hxO)).contMDiffAt).comp w (hc w)).congr_of_eventuallyEq ?_
    have hl : Continuous (fun z : Sphere => (x,z)) := continuous_const.prodMk continuous_id
    filter_upwards [hl.continuousAt.preimage_mem_nhds
        (h.open_interior.mem_nhds (show (x,w) ∈ F.interiorSet from hx)),
      hc.continuous.continuousAt.preimage_mem_nhds (ho.mem_nhds hxO)] with z hz hz'
    exact (he z x (show (x,z) ∈ F.interiorSet from hz).1 hz').symm
  exact (hA.jet d h hx).eq (d.round_jet hs) .rfl

theorem Phase.laplaceP_germ (F : Phase) (g : Field) (w : Sphere)
    (hx : x ∈ F.S w) {φ ψ : Ambient → ℝ} (he : φ =ᶠ[𝓝 x] ψ) :
    F.laplaceP g w φ x = F.laplaceP g w ψ x := by
  obtain ⟨⟨s,y⟩,hz,rfl⟩ := hx
  have hh := he.comp_tendsto ((F.chart w hz.1).1.continuous.continuousAt (x := y))
  have hp : F.pullScalar w φ s =ᶠ[𝓝 y] F.pullScalar w ψ s := hh
  simp only [laplaceP,F.u_X w hz,F.foot_X,Chart.scalarLaplace,Chart.metricTrace,
    Chart.scalarHessian,Chart.oneFormD,hp.fderiv.fderiv_eq (𝕜 := ℝ),hp.fderiv_eq (𝕜 := ℝ)]

theorem Phase.C_germ (F : Phase) (g : Field) (h : S2 F) (d : Direction w)
    (hx : x ∈ F.inside w) (i : ℕ) {φ ψ : Ambient → ℝ} (he : φ =ᶠ[𝓝 x] ψ) :
    F.C w g d i φ x = F.C w g d i ψ x := by
  refine Filter.EventuallyEq.iteratedDeriv_eq i ?_
  filter_upwards [h.arc_inside d hx] with t ht using F.laplaceP_germ g _ ht.1 he

end Curvature.Initial.ForcedStrip
