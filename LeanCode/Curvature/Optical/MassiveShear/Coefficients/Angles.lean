import Curvature.Optical.MassiveShear.Coefficients.Metric
import Curvature.Optical.NormalizedPhase.Labels

/-!
# Angular patches

For `st:fd116-1:coefficients`. A patch is an angular coordinate domain of the sphere with a smooth
round orthonormal frame `(a₁,a₂)`. The window in it stands for the rectangle `I_θ` of the lemma and
its compact closure. The vectors `ω`, `a₁`, `a₂` form an orthonormal basis of `ℝ³` which is smooth
in the coordinates.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space planeAt planeAt_eq)
open Dispersive (angularD angularD_of_line line line_zero line_deriv)
open Initial.Coercivity (radial radial_smooth radial_unit)
open NormalizedPhase (AngularBasis SmoothFrame chartVelocity chart_radial_smooth angularD_chart)
open Sharp (X)
open Sobolev (axis)

/-- An angular coordinate domain with a smooth round orthonormal frame and a compact set of
angles in it. -/
structure Patch extends Window where
  ψ : OpenPartialHomeomorph Sphere X
  atlas : ψ ∈ maximalAtlas 𝓘(ℝ,X) ∞ Sphere
  O : Set Sphere
  a : ∀ θ : Sphere, AngularBasis θ
  frame : SmoothFrame O a
  inside : W ⊆ ψ.target ∩ ψ.symm ⁻¹' O

/-- Every angle lies in the interior of the compact set of a patch. -/
theorem Patch.exists (θ : Sphere) : ∃ P : Patch, θ ∈ P.ψ.source ∧ P.K ∈ 𝓝 (P.ψ θ) := by
  obtain ⟨O,a,hθ,ha⟩ := NormalizedPhase.exists_smoothFrame θ
  let ψ : OpenPartialHomeomorph Sphere X := chartAt X θ
  have hs : θ ∈ ψ.source := mem_chart_source X θ
  have hW : IsOpen (ψ.target ∩ ψ.symm ⁻¹' O) := ψ.isOpen_inter_preimage_symm ha.isOpen
  have hm : ψ θ ∈ ψ.target ∩ ψ.symm ⁻¹' O :=
    ⟨ψ.map_source hs,by rw [mem_preimage,ψ.left_inv hs]; exact hθ⟩
  obtain ⟨K,hK,hmK,hKW⟩ := exists_compact_subset hW hm
  exact ⟨⟨⟨_,K,hW,hK,hKW⟩,ψ,chart_mem_maximalAtlas θ,O,a,ha,Subset.rfl⟩,hs,
    mem_interior_iff_mem_nhds.mp hmK⟩

namespace Patch

variable (P : Patch)

/-- The angle with the given coordinates. -/
def ang (ϑ : X) : Sphere := P.ψ.symm ϑ

/-- The unit vector `ω(θ)`. -/
def dir (ϑ : X) : Space := (P.ang ϑ).val

/-- The frame vectors `a_m` in `ℝ³`. -/
def e (m : Fin 2) (ϑ : X) : Space := (P.a (P.ang ϑ) m).val

/-- The coordinate velocity of the frame vector `a_m`. -/
def vel (m : Fin 2) (ϑ : X) : X := chartVelocity P.ψ (P.ang ϑ) (P.e m ϑ)

variable {ϑ : X}

theorem ang_mem (hϑ : ϑ ∈ P.W) : P.ang ϑ ∈ P.ψ.source := P.ψ.map_target (P.inside hϑ).1

theorem ψ_ang (hϑ : ϑ ∈ P.W) : P.ψ (P.ang ϑ) = ϑ := P.ψ.right_inv (P.inside hϑ).1

theorem ang_smooth (hϑ : ϑ ∈ P.W) : ContMDiffAt 𝓘(ℝ,X) (𝓡 2) ∞ P.ang ϑ :=
  (contMDiffOn_symm_of_mem_maximalAtlas P.atlas).contMDiffAt
    (P.ψ.open_target.mem_nhds (P.inside hϑ).1)

theorem dir_smooth : ContDiffOn ℝ ∞ P.dir P.W := fun ϑ hϑ =>
  ((contMDiff_coe_sphere.contMDiffAt (x := P.ang ϑ)).comp ϑ
    (P.ang_smooth hϑ)).contDiffAt.contDiffWithinAt

theorem e_smooth (m : Fin 2) : ContDiffOn ℝ ∞ (P.e m) P.W := fun ϑ hϑ =>
  (((P.frame.smooth m).contMDiffAt (P.frame.isOpen.mem_nhds (P.inside hϑ).2)).comp ϑ
    (P.ang_smooth hϑ)).contDiffAt.contDiffWithinAt

theorem vel_smooth (m : Fin 2) : ContDiffOn ℝ ∞ (P.vel m) P.W := fun ϑ hϑ =>
  ((((chart_radial_smooth P.atlas (P.ang_mem hϑ)).fderiv_right (m := ∞) (by simp)).comp ϑ
    ((P.dir_smooth).contDiffAt (P.isOpen.mem_nhds hϑ))).clm_apply
      ((P.e_smooth m).contDiffAt (P.isOpen.mem_nhds hϑ))).contDiffWithinAt

variable (ϑ)

theorem dir_unit : ⟪P.dir ϑ,P.dir ϑ⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq,dir,norm_eq_of_mem_sphere,one_pow]

theorem e_ortho (l m : Fin 2) : ⟪P.e l ϑ,P.e m ϑ⟫ = if l = m then 1 else 0 :=
  orthonormal_iff_ite.mp (P.a (P.ang ϑ)).orthonormal l m

theorem e_mem (m : Fin 2) : P.e m ϑ ∈ planeAt (P.ang ϑ) := (P.a (P.ang ϑ) m).property

theorem dir_e (m : Fin 2) : ⟪P.dir ϑ,P.e m ϑ⟫ = 0 := by
  have h := P.e_mem ϑ m
  rw [planeAt_eq,Submodule.mem_orthogonal_singleton_iff_inner_right] at h
  exact h

theorem e_dir (m : Fin 2) : ⟪P.e m ϑ,P.dir ϑ⟫ = 0 := (real_inner_comm _ _).trans (P.dir_e ϑ m)

/-- The expansion of a vector in the basis `ω`, `a₁`, `a₂`. -/
theorem expand (v : Space) : ⟪v,P.dir ϑ⟫ • P.dir ϑ + ∑ m, ⟪v,P.e m ϑ⟫ • P.e m ϑ = v := by
  have hm : v - ⟪v,P.dir ϑ⟫ • P.dir ϑ ∈ planeAt (P.ang ϑ) := by
    rw [planeAt_eq,Submodule.mem_orthogonal_singleton_iff_inner_right]
    change ⟪P.dir ϑ,v - ⟪v,P.dir ϑ⟫ • P.dir ϑ⟫ = 0
    rw [inner_sub_right,real_inner_smul_right,P.dir_unit,mul_one,real_inner_comm,sub_self]
  have h := congrArg (planeAt (P.ang ϑ)).subtype ((P.a (P.ang ϑ)).sum_repr' ⟨_,hm⟩)
  rw [map_sum] at h
  refine eq_sub_iff_add_eq'.mp (Eq.trans (Finset.sum_congr rfl fun m _ => ?_) h)
  rw [map_smul]
  change _ = ⟪P.e m ϑ,v - ⟪v,P.dir ϑ⟫ • P.dir ϑ⟫ • P.e m ϑ
  rw [inner_sub_right,real_inner_smul_right,P.e_dir,mul_zero,sub_zero,real_inner_comm]

/-- The square length in the basis `ω`, `a₁`, `a₂`. -/
theorem norm_sq (v : Space) : ‖v‖^2 = ⟪v,P.dir ϑ⟫^2 + ∑ m, ⟪v,P.e m ϑ⟫^2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => rw [← P.expand ϑ v]
  simp only [Fin.sum_univ_two,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,P.dir_unit,P.e_ortho,P.dir_e,P.e_dir,if_true,mul_zero,mul_one,add_zero,
    zero_add,Fin.zero_eq_one_iff,Fin.one_eq_zero_iff,OfNat.ofNat_ne_one,if_false]
  ring

variable {ϑ}

/-- The angular derivative of a function on the sphere in a frame direction. -/
theorem angular_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Sphere → F}
    (hϑ : ϑ ∈ P.W) (hf : DifferentiableAt ℝ (fun η => f (P.ang η)) ϑ) (m : Fin 2) :
    angularD f (P.ang ϑ) (P.a (P.ang ϑ) m) = fderiv ℝ (fun η => f (P.ang η)) ϑ (P.vel m ϑ) := by
  have h := angularD_chart P.atlas (P.ang_mem hϑ) (f := f) (by rw [P.ψ_ang hϑ]; exact hf)
    (P.a (P.ang ϑ) m)
  rw [P.ψ_ang hϑ] at h
  exact h

/-- The velocities of the frame vectors are the frame vectors. -/
theorem dir_vel (hϑ : ϑ ∈ P.W) (m : Fin 2) : fderiv ℝ P.dir ϑ (P.vel m ϑ) = P.e m ϑ := by
  have hd : DifferentiableAt ℝ P.dir ϑ :=
    (P.dir_smooth.contDiffAt (P.isOpen.mem_nhds hϑ)).differentiableAt (by simp)
  refine (P.angular_comp (f := Subtype.val) hϑ hd m).symm.trans ?_
  obtain ⟨u,hu⟩ := (Angular.identifyPlane (P.ang ϑ)).surjective (P.a (P.ang ϑ) m)
  change _ = (P.a (P.ang ϑ) m).val
  rw [← hu]
  exact Dispersive.angularD_apply _ (P.ang ϑ) u

end Patch
end Curvature.Optical.MassiveShear
