import Curvature.Geometry.NormalFoliation

/-!
# The evolution of the second form

For `sc:geometry:lapse`, commute the ambient derivatives of the unit
normal in the time and space directions. The normal slot in the
electric tensor is the third slot of the covariant curvature.
-/

open Filter Module Set VectorField
open scoped ContDiff Topology
noncomputable section

namespace Curvature.NormalFoliation
open Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The spatial tensor R(T,·,T,·). -/
def electric (n : ℝ × E → ℝ) (g : ℝ × E → Form (ℝ × E)) (z : ℝ × E) : Form E :=
  let α := (g z).flip (normal n z)
  let R := (curvatureOp (christoffel g) z (normal n z)).comp (spaceL E)
  ((spaceL E).precomp ℝ).comp ((ContinuousLinearMap.compL ℝ (ℝ × E) (ℝ × E) ℝ α).comp R)

theorem electric_apply (n : ℝ × E → ℝ) (g : ℝ × E → Form (ℝ × E))
    (z : ℝ × E) (u v : E) :
    electric n g z u v =
      curvatureValue g z (normal n z) (space u) (normal n z) (space v) := rfl

namespace Block
variable [FiniteDimensional ℝ E] {U : Set (ℝ × E)} {n : ℝ × E → ℝ}
    {h : ℝ × E → Form E} {g : ℝ × E → Form (ℝ × E)} {z : ℝ × E}
    (B : Block U n h g)
include B

theorem electric_smooth : ContDiffOn ℝ ∞ (electric n g) U := by
  letI := FiniteDimensional.complete ℝ E
  have ha := ((flipOp (E := ℝ × E) (F := ℝ)).contDiff.comp_contDiffOn
    B.ambient.smooth).clm_apply B.normal_smooth
  have hR := ((contDiffOn_curvatureOp B.isOpen B.ambient.smooth_christoffel).clm_apply
    B.normal_smooth).clm_comp (contDiffOn_const (c := spaceL E))
  have hp : ContDiffOn ℝ ∞ (fun _ : ℝ × E => (spaceL E).precomp ℝ
      (τ := RingHom.id ℝ)) U := contDiffOn_const
  let L : Lin (Lin (ℝ × E) ℝ) (Lin (Lin (ℝ × E) (ℝ × E)) (Lin (ℝ × E) ℝ)) :=
    ContinuousLinearMap.compL ℝ (ℝ × E) (ℝ × E) ℝ
  exact hp.clm_comp ((L.contDiff.comp_contDiffOn ha).clm_comp hR)

theorem electric_symm (hz : z ∈ U) (u v : E) :
    electric n g z u v = electric n g z v u := by
  letI := FiniteDimensional.complete ℝ E
  exact B.ambient.pair_symmetry hz _ _ _ _

theorem curvature_normal (hz : z ∈ U) (u v : E) :
    g z (curvatureOp (christoffel g) z (time E) (space u) (normal n z)) (space v) =
      -(n z * electric n g z u v) := by
  letI := FiniteDimensional.complete ℝ E
  change curvatureValue g z (time E) _ _ _ = _
  rw [B.ambient.curvatureValue_swap_last hz,← B.lapse_normal hz,electric_apply]
  simp only [curvatureValue,map_smul,smul_apply,smul_eq_mul]

theorem spatial_time_normal (hz : z ∈ U) (u v : E) :
    g z (vectorDeriv (christoffel g) (fun _ => space u)
      (vectorDeriv (christoffel g) (fun _ => time E) (normal n)) z) (space v) =
      hessian h n z u v := by
  have he : vectorDeriv (christoffel g) (fun _ => time E) (normal n) =ᶠ[𝓝 z]
      (spaceL E) ∘ grad h n :=
    mem_of_superset (B.isOpen.mem_nhds hz) fun _ hy => B.time_normal hy
  have hd := ((B.grad_smooth B.lapse).contDiffAt (B.isOpen.mem_nhds hz)).differentiableAt (by simp)
  rw [vectorDeriv,he.fderiv_eq,he.eq_of_nhds,
    ((spaceL E).hasFDerivAt.comp z hd.hasFDerivAt).fderiv]
  simp only [Function.comp_apply,ContinuousLinearMap.comp_apply,spaceL_apply,
    B.gamma_space_space hz,map_add,add_apply,map_sub,sub_apply,map_smul,smul_apply,
    B.orthogonal hz,smul_zero,sub_zero,B.space_space hz,← B.grad_derivative hz]

theorem normal_commutator (hz : z ∈ U) (u : E) :
    fderiv ℝ (fun y => normalD n g y u) z (time E) +
      christoffel g z (time E) (normalD n g z u) =
      curvatureOp (christoffel g) z (time E) (space u) (normal n z) +
        vectorDeriv (christoffel g) (fun _ => space u)
          (vectorDeriv (christoffel g) (fun _ => time E) (normal n)) z := by
  letI := FiniteDimensional.complete ℝ E
  have hd := (B.ambient.smooth_christoffel.contDiffAt
    (B.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have he := curvatureOp_eq_commutator hd (differentiableAt_const (time E))
    (differentiableAt_const (space u)) ((B.normal_smooth.contDiffAt
      (B.isOpen.mem_nhds hz)).of_le (show (2 : WithTop ℕ∞) ≤ ∞ from
        ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
  have hb : lieBracket ℝ (fun _ : ℝ × E => time E) (fun _ => space u) z = 0 := by
    simp [lieBracket_eq]
  have hv : vectorDeriv (christoffel g)
      (lieBracket ℝ (fun _ => time E) (fun _ => space u)) (normal n) z = 0 := by
    simp only [vectorDeriv,hb,map_zero,zero_apply,add_zero]
  rw [he,hv,sub_zero,sub_add_cancel]
  rfl

theorem time_spatial_pair (hz : z ∈ U) (u v : E) :
    g z (normalD n g z u) (christoffel g z (time E) (space v)) =
      n z * square h (k n g) z u v := by
  have ho : g z (normalD n g z u) (normal n z) = 0 := by
    rw [B.normalD_eq hz u,B.ambient.symm z hz,map_neg,B.orthogonal hz,neg_zero]
  rw [B.gamma_time_space hz,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    ho,mul_zero,square_apply]
  rw [k_apply]
  ring

theorem k_electric (hz : z ∈ U) (u v : E) :
    fderiv ℝ (k n g) z (time E) u v =
      -hessian h n z u v + n z * electric n g z u v - n z * square h (k n g) z u v := by
  have hd := (B.k_smooth.contDiffAt (B.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hY := (B.normalD_smooth.clm_apply (contDiffOn_const (c := u))).contDiffAt
    (B.isOpen.mem_nhds hz) |>.differentiableAt (by simp)
  rw [← form_derivative hd]
  change fderiv ℝ (fun y => -g y (normalD n g y u) (space v)) z (time E) = _
  rw [fderiv_fun_neg,neg_apply,B.ambient.vector_compatible hz _ hY
    (differentiableAt_const (space v)), fderiv_const_apply,zero_apply,zero_add,
    B.normal_commutator hz,map_add,add_apply,B.curvature_normal hz,
    B.spatial_time_normal hz,B.time_spatial_pair hz]
  ring

end Block
end Curvature.NormalFoliation
