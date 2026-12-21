import Curvature.Initial.Structure.Commutator.Divergence

/-!
# Scalar commutators with the leaf Laplacian

Lemma 53.5 (`st:x3-067:leaf-commutators`).
Apply the transport identity to the projected gradient. The
second commutator follows by differentiating the reciprocal
lapse factor and expanding a product on the same level.
-/

open Filter Module Set IsManifold Manifold VectorField
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M} {X : TangentField V M}

local notation "I" => 𝓘(ℝ,V)
local notation "J" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {Y : TangentField V M} {f : M → ℝ}
local notation "Z" => transport g u
local notation "lg" => (fun r => Real.log (lapse g u r))

theorem adjusted_div_congr (he : ∀ᶠ q in 𝓝 p, X q = Y q) :
    D.adjustedDiv X p = D.adjustedDiv Y p := by
  have hh : D.metric.vectorDerivative X p = D.metric.vectorDerivative Y p := by
    ext v
    obtain ⟨W,_,rfl⟩ := prescribed p v
    exact D.metric.toSmoothMetric.cov_congr (X := W) rfl he
  rw [adjustedDiv,adjustedDiv,ambientDiv,ambientDiv,hh,act,act,he.self_of_nhds]

theorem adjusted_linear (hp : p ∈ U) (hX : SmoothOn X U) (hY : SmoothOn Y U) (b : ℝ) :
    D.adjustedDiv (X + b • Y) p = D.adjustedDiv X p + b * D.adjustedDiv Y p := by
  letI := tangent_finite I p
  have he : (D.metric.vectorDerivative (X + b • Y) p).toLinearMap =
      (D.metric.vectorDerivative X p).toLinearMap +
      b • (D.metric.vectorDerivative Y p).toLinearMap := by
    apply LinearMap.ext
    intro v
    obtain ⟨W,_,rfl⟩ := prescribed p v
    exact D.metric.toSmoothMetric.cov_linear_field W
      ((hX.contMDiffAt (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp))
      ((hY.contMDiffAt (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp)) b
  have hl : act (X + b • Y) lg p = act X lg p + b * act Y lg p :=
    (map_add (mvfderiv I lg p) (X p) (b • Y p)).trans
      (congrArg (mvfderiv I lg p (X p) + ·) (map_smul (mvfderiv I lg p) b (Y p)))
  simp only [adjustedDiv,ambientDiv,he,map_add,map_smul,hl,smul_eq_mul]
  ring

theorem adjusted_smul (hp : p ∈ U) (hX : SmoothOn X U)
    (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U) :
    D.adjustedDiv (f • X) p = act X f p + f p * D.adjustedDiv X p := by
  letI := tangent_finite I p
  have he : (D.metric.vectorDerivative (f • X) p).toLinearMap =
      (mvfderiv I f p).toLinearMap.smulRight (X p) +
      f p • (D.metric.vectorDerivative X p).toLinearMap := by
    apply LinearMap.ext
    intro v
    obtain ⟨W,_,rfl⟩ := prescribed p v
    exact D.metric.toSmoothMetric.cov_leibniz W
      ((hX.contMDiffAt (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp))
      ((hf.contMDiffAt (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp))
  have hl : act (f • X) lg p = f p * act X lg p := map_smul (mvfderiv I lg p) _ _
  rw [adjustedDiv,hl,ambientDiv,he,map_add,map_smul,LinearMap.trace_smulRight,adjustedDiv,
    ambientDiv,smul_eq_mul]
  change act X f p + _ - _ = _
  ring

theorem smooth_c : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ D.c U := D.smooth_lapse.mul D.smooth_mean

def flux (f : M → ℝ) : TangentField V M :=
  D.c • dP g u f - (2:ℝ) • fun p => D.raisedB p (dP g u f p)

theorem transport_laplace (hp : p ∈ U) (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U) :
    act Z (D.levelLaplace f) p - D.levelLaplace (act Z f) p =
      D.adjustedDiv (D.flux f) p - D.c p * D.levelLaplace f p := by
  let X := dP g u f
  let Y := dP g u (act Z f)
  let W := mlieBracket I Z X
  have hX : SmoothOn X U := D.smooth_dP hf
  have hs := Optical.smooth_action D.metric.toSmoothMetric D.open_set D.smooth_transport hf
  have hY : SmoothOn Y U := D.smooth_dP hs
  have hW : SmoothOn W U := Atlas.bracket_smooth D.open_set D.smooth_transport hX
  have he : D.adjustedDiv (D.flux f) p =
      D.adjustedDiv ((D.c • X + (1:ℝ) • W) + (-1:ℝ) • Y) p := by
    apply D.adjusted_div_congr
    filter_upwards [D.open_set.eventually_mem hp] with r hr
    change D.c r • X r - (2:ℝ) • D.raisedB r (X r) =
      (D.c r • X r + (1:ℝ) • W r) + (-1:ℝ) • Y r
    have hh : W r = Y r - (2:ℝ) • D.raisedB r (X r) := D.gradient_bracket hr hf
    rw [hh,one_smul,neg_one_smul]
    abel
  have hq : D.adjustedDiv X =ᶠ[𝓝 p] D.levelLaplace f :=
    (D.open_set.eventually_mem hp).mono fun _ hr => D.adjusted_gradient hf hr
  have hz : act Z (D.adjustedDiv X) p = act Z (D.levelLaplace f) p :=
    DFunLike.congr_fun (hq.mfderiv_eq («I» := I) (I' := 𝓘(ℝ,ℝ))) (Z p)
  have hc := D.smooth_c.smul_section hX
  have hw : SmoothOn (D.c • X + (1:ℝ) • W) U := by
    rw [one_smul]
    exact hc.add_section hW
  rw [he,D.adjusted_linear hp hw hY,D.adjusted_linear hp hc hW,
    D.adjusted_smul hp hX D.smooth_c,hq.self_of_nhds,← hz,← D.adjusted_gradient hs hp]
  change _ - D.adjustedDiv Y p = _
  rw [← D.adjustedDiv_transport hp hX]
  dsimp only [W,Y]
  ring

end Curvature.Initial.LocalLevels.Data

open Filter Module Set IsManifold Manifold VectorField
open scoped ContDiff Manifold Topology Real

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M} {X : TangentField V M}

local notation "I" => 𝓘(ℝ,V)
local notation "J" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {f h : M → ℝ}
local notation "Z" => transport g u
local notation "N" => normal g u
local notation "a" => lapse g u
local notation "lg" => (fun r => Real.log (lapse g u r))

include D in
theorem dP_mul (hp : p ∈ U) (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U)
    (hh : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ h U) :
    dP g u (f*h) p = f p • dP g u h p + h p • dP g u f p := by
  apply D.metric.nondegenerate p
  ext v
  rw [map_add,map_smul,map_smul,add_apply,smul_apply,smul_apply,
    D.dP_pair hp,D.dP_pair hp,D.dP_pair hp,
    mvfderiv_mul ((hf.contMDiffAt (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp))
      ((hh.contMDiffAt (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp)),
    add_apply,smul_apply,smul_apply]

include D in
theorem gradient_action (hp : p ∈ U) (f h : M → ℝ) :
    act (dP g u f) h p = g p (dP g u f p) (dP g u h p) := by
  rw [D.metric.symm,D.dP_pair hp,dP,D.proj_idem hp]
  rfl

theorem laplace_product (hp : p ∈ U) (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U)
    (hh : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ h U) :
    D.levelLaplace (f*h) p =
      f p * D.levelLaplace h p + h p * D.levelLaplace f p +
      2 * g p (dP g u f p) (dP g u h p) := by
  have he : D.adjustedDiv (dP g u (f*h)) p =
      D.adjustedDiv (f • dP g u h + (1:ℝ) • (h • dP g u f)) p := by
    apply D.adjusted_div_congr
    filter_upwards [D.open_set.eventually_mem hp] with x hx
    rw [one_smul]
    exact D.dP_mul hx hf hh
  rw [← D.adjusted_gradient (hf.mul hh) hp,he,
    D.adjusted_linear hp (hf.smul_section (D.smooth_dP hh)) (hh.smul_section (D.smooth_dP hf)),
    D.adjusted_smul hp (D.smooth_dP hh) hf,D.adjusted_smul hp (D.smooth_dP hf) hh,
    D.adjusted_gradient hh hp,D.adjusted_gradient hf hp,D.gradient_action hp,D.gradient_action hp,
    D.metric.symm p (dP g u h p)]
  ring

theorem laplace_diff (hp : p ∈ U) (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U) :
    MDifferentiableAt I 𝓘(ℝ,ℝ) (D.levelLaplace f) p := by
  have hs : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ lg U := by
    intro r hr
    exact ((Real.contDiffAt_log.mpr (D.lapse_pos hr).ne').comp_contMDiffAt
      (D.smooth_lapse.contMDiffAt (D.open_set.mem_nhds hr))).contMDiffWithinAt
  have ht := ((Optical.smooth_action D.metric.toSmoothMetric D.open_set (D.smooth_dP hf) hs
    ).contMDiffAt (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp)
  have he : D.levelLaplace f =ᶠ[𝓝 p] D.adjustedDiv (dP g u f) :=
    (D.open_set.eventually_mem hp).mono fun _ hq => (D.adjusted_gradient hf hq).symm
  exact ((D.ambientDiv_diff_at hp (D.smooth_dP hf)).sub ht).congr_of_eventuallyEq he

theorem weighted_time (hp : p ∈ U) (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U) :
    a p ^ 2 * normalAction g u (fun r => (a r)⁻¹ * D.levelLaplace f r) p =
    - q g u p * D.levelLaplace f p + act Z (D.levelLaplace f) p := by
  let L := D.levelLaplace f
  let W := fun r => (a r)⁻¹ * L r
  have ha := (D.smooth_lapse.contMDiffAt (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp)
  have hi : MDifferentiableAt I 𝓘(ℝ,ℝ) (fun r => (a r)⁻¹) p :=
    (((hasDerivAt_inv (D.lapse_pos hp).ne').differentiableAt).mdifferentiableAt.comp p ha)
  have hw : MDifferentiableAt I 𝓘(ℝ,ℝ) W p := hi.mul (D.laplace_diff hp hf)
  have he : L =ᶠ[𝓝 p] a * W := by
    filter_upwards [D.open_set.eventually_mem hp] with r hr
    exact (mul_inv_cancel_left₀ (D.lapse_pos hr).ne' (L r)).symm
  have h : act Z (D.levelLaplace f) p =
      a p * (a p * act N W p + W p * q g u p) := by
    change mvfderiv I L p (a p • N p) = _
    have hd : mvfderiv I L p = mvfderiv I (a * W) p := he.mfderiv_eq
    rw [map_smul,hd,mvfderiv_mul ha hw,add_apply,smul_apply,smul_apply]
    rfl
  rw [h]
  change a p^2 * act N W p = -q g u p * L p + a p * (a p * act N W p + W p * q g u p)
  rw [show a p * (a p * act N W p + W p * q g u p) =
    a p ^ 2 * act N W p + (a p * W p) * q g u p by ring,
    show a p * W p = L p from he.self_of_nhds.symm]
  ring

theorem normal_laplace (hp : p ∈ U) (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U) :
    a p^2 * (normalAction g u (fun r => (a r)⁻¹ * D.levelLaplace f r) p -
      (a p)⁻¹ * D.levelLaplace (normalAction g u f) p) =
    - q g u p * D.levelLaplace f p +
    (act Z (D.levelLaplace f) p - D.levelLaplace (act Z f) p) +
    2 * g p (dP g u a p) (dP g u (normalAction g u f) p) +
    D.levelLaplace a p * normalAction g u f p := by
  have h : act Z f = a * normalAction g u f := by
    funext x
    exact map_smul (mvfderiv I f x) (a x) (N x)
  have hn : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (normalAction g u f) U :=
    Optical.smooth_action D.metric.toSmoothMetric D.open_set D.smooth_normal hf
  rw [mul_sub,D.weighted_time hp hf,h,D.laplace_product hp D.smooth_lapse hn,
    ← mul_assoc (a p^2),sq,mul_assoc (a p) (a p),mul_inv_cancel₀ (D.lapse_pos hp).ne']
  ring

end Curvature.Initial.LocalLevels.Data
