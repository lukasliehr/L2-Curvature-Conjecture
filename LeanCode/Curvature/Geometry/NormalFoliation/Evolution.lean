import Curvature.Geometry.NormalFoliation.Block

/-!
# Evolution of the spatial metric and cometric

For `st:geometry:metric-evolution-lemma`, differentiate the block
identities at fixed vectors and apply the Levi-Civita formula. The
geometric definition of k fixes the sign. Use the actual ambient
inverse to differentiate spatial covectors in the time direction.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.NormalFoliation
open Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (ℝ × E)} {n : ℝ × E → ℝ} {h : ℝ × E → Form E}
    {g : ℝ × E → Form (ℝ × E)} {z : ℝ × E}

theorem form_derivative {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : P → Form E} {x : P} (hd : DifferentiableAt ℝ A x) (w : P) (u v : E) :
    fderiv ℝ (fun y => A y u v) x w = fderiv ℝ A x w u v :=
  DFunLike.congr_fun (hasFDerivAt_eval (hasFDerivAt_eval hd.hasFDerivAt u) v).fderiv w

namespace Block
variable (B : Block U n h g)
include B

theorem dg (hz : z ∈ U) : DifferentiableAt ℝ g z :=
  (B.ambient.smooth.contDiffAt (B.isOpen.mem_nhds hz)).differentiableAt (by simp)

theorem dh (hz : z ∈ U) : DifferentiableAt ℝ h z :=
  (B.spatial.contDiffAt (B.isOpen.mem_nhds hz)).differentiableAt (by simp)

theorem dn (hz : z ∈ U) : DifferentiableAt ℝ n z :=
  (B.lapse.contDiffAt (B.isOpen.mem_nhds hz)).differentiableAt (by simp)

theorem d_time_time (hz : z ∈ U) (w : ℝ × E) :
    fderiv ℝ g z w (time E) (time E) = -2 * n z * fderiv ℝ n z w := by
  have he : (fun y => g y (time E) (time E)) =ᶠ[𝓝 z] fun y => -(n y)^2 :=
    mem_of_superset (B.isOpen.mem_nhds hz) fun _ hy => B.time_time hy
  rw [← form_derivative (B.dg hz),he.fderiv_eq]
  erw [((B.dn hz).hasFDerivAt.pow 2).neg.fderiv]
  simp only [neg_apply, smul_apply, smul_eq_mul, two_smul, Nat.reduceSub, pow_one]
  ring

theorem d_time_space (hz : z ∈ U) (w : ℝ × E) (v : E) :
    fderiv ℝ g z w (time E) (space v) = 0 := by
  have he : (fun y => g y (time E) (space v)) =ᶠ[𝓝 z] fun _ => 0 :=
    mem_of_superset (B.isOpen.mem_nhds hz) fun _ hy => B.time_space hy v
  rw [← form_derivative (B.dg hz),he.fderiv_eq,fderiv_const_apply,zero_apply]

theorem d_space_time (hz : z ∈ U) (w : ℝ × E) (v : E) :
    fderiv ℝ g z w (space v) (time E) = 0 := by
  rw [B.ambient.fderiv_symm hz,B.d_time_space hz]

theorem d_space_space (hz : z ∈ U) (w : ℝ × E) (u v : E) :
    fderiv ℝ g z w (space u) (space v) = fderiv ℝ h z w u v := by
  have he : (fun y => g y (space u) (space v)) =ᶠ[𝓝 z] fun y => h y u v :=
    mem_of_superset (B.isOpen.mem_nhds hz) fun _ hy => B.space_space hy u v
  rw [← form_derivative (B.dg hz),he.fderiv_eq,form_derivative (B.dh hz)]

theorem lapse_normal (hz : z ∈ U) : n z • normal n z = time E := by
  rw [normal,smul_inv_smul₀ (B.positive _ hz).ne']

/-- The connection product rule applied to the constant field ∂ₜ = nT. -/
theorem derivative_time (hz : z ∈ U) (w : ℝ × E) :
    christoffel g z w (time E) =
      fderiv ℝ n z w • normal n z +
        n z • (fderiv ℝ (normal n) z w + christoffel g z w (normal n z)) := by
  have he : n • normal n =ᶠ[𝓝 z] fun _ => time E :=
    mem_of_superset (B.isOpen.mem_nhds hz) fun _ hy => B.lapse_normal hy
  have hd := (B.normal_smooth.contDiffAt (B.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have he' := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) w
  rw [fderiv_smul (B.dn hz) hd,fderiv_const_apply,add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,zero_apply] at he'
  rw [smul_add,← map_smul (christoffel g z w),B.lapse_normal hz,← add_assoc,add_comm _ (n z • _),he',zero_add]

theorem mixed_lower (hz : z ∈ U) (u v : E) :
    g z (christoffel g z (space u) (time E)) (space v) = -n z * k n g z u v := by
  rw [B.derivative_time hz,← normalD_apply,map_add,add_apply,map_smul,smul_apply,
    B.orthogonal hz,smul_zero,zero_add,map_smul,smul_apply,smul_eq_mul,k_apply]
  ring

theorem metric_evolution (hz : z ∈ U) (u v : E) :
    fderiv ℝ h z (time E) u v = -2 * n z * k n g z u v := by
  have he := B.ambient.christoffel_lower hz (space u) (time E) (space v)
  rw [B.mixed_lower hz,B.d_time_space hz,B.d_space_space hz,B.d_space_time hz] at he
  linarith

theorem k_symm (hz : z ∈ U) (u v : E) : k n g z u v = k n g z v u := by
  have he := B.ambient.fderiv_symm hz (time E) (space u) (space v)
  rw [B.d_space_space hz,B.d_space_space hz,B.metric_evolution hz,B.metric_evolution hz] at he
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) (B.positive z hz).ne') he

variable [FiniteDimensional ℝ E]

theorem inverse_evolution (hz : z ∈ U) (α β : Lin E ℝ) :
    fderiv ℝ (fun y => α ((h y).inverse β)) z (time E) =
      2 * n z * raised h (k n g) z α β := by
  letI := FiniteDimensional.complete ℝ E
  let s := ContinuousLinearMap.snd ℝ ℝ E
  have he : (fun y => α ((h y).inverse β)) =ᶠ[𝓝 z]
      fun y => cometric g y (α.comp s) (β.comp s) := by
    filter_upwards [B.isOpen.mem_nhds hz] with y hy
    rw [cometric,show s = ContinuousLinearMap.snd ℝ ℝ E from rfl,B.inverse_space hy]
    rfl
  rw [he.fderiv_eq,B.ambient.cometric_deriv hz,show s = ContinuousLinearMap.snd ℝ ℝ E from rfl,
    B.inverse_space hz,B.inverse_space hz,B.d_space_space hz,B.metric_evolution hz,raised]
  ring

end Block
end Curvature.NormalFoliation
