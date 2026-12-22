import Curvature.Initial.Local.Rotation.Frame
import Curvature.Optical.NormalizedPhase.AngleCharts
import Curvature.Optical.PreparedInitial.Basis

/-!
# Round orthonormal coordinates of the labels

For Lemmas `st:fd119-1:slice-transport` and `st:fd119-1:slice-metric`. An orthonormal basis of
`T_ωS²` identifies `E_ω = ℝ × T*_ωS²` isometrically with ℝ³. Projecting a coordinate axis to
the tangent planes and completing by the cross product gives such bases which are smooth
near any given angle, so no global frame is needed.
-/

open Filter Set Manifold Module
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.NormalizedPhase

open Angular (Sphere Space planeAt planeAt_eq planeAt_finrank)
open Initial.Local.Rotation (patch open_patch cover frame frame_spec frame_smooth positive)
open Sobolev (axis)

/-- An orthonormal basis of the tangent plane of the sphere. -/
abbrev AngularBasis (θ : Sphere) := OrthonormalBasis (Fin 2) ℝ (planeAt θ)

section Iso

variable {θ : Sphere} (e : AngularBasis θ)

theorem dual_norm_sq (α : planeAt θ →L[ℝ] ℝ) : ‖α‖^2 = α (e 0)^2 + α (e 1)^2 := by
  let a := (InnerProductSpace.toDual ℝ (planeAt θ)).symm α
  have ha (v : planeAt θ) : ⟪a,v⟫ = α v := InnerProductSpace.toDual_symm_apply
  have hn : ‖a‖ = ‖α‖ := LinearIsometryEquiv.norm_map _ _
  have hs := e.sum_sq_norm_inner_left a
  simp only [Fin.sum_univ_two,ha,hn,Real.norm_eq_abs,sq_abs] at hs
  exact hs.symm

/-- The isometry of the labels with ℝ³ defined by an orthonormal basis. -/
def labelIso : PhaseSpace θ ≃ₗᵢ[ℝ] Space :=
  { PreparedInitial.frameEquiv e.toBasis with
    norm_map' := fun z => by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq,WithLp.prod_norm_sq_eq_of_L2,dual_norm_sq e,
        Fin.sum_univ_three,Real.norm_eq_abs,sq_abs,add_assoc]
      change z.fst^2 + ((z.snd (e.toBasis 0))^2 + (z.snd (e.toBasis 1))^2) = _
      rw [e.coe_toBasis] }

theorem labelIso_apply (z : PhaseSpace θ) :
    labelIso e z = WithLp.toLp 2 ![z.fst,z.snd (e 0),z.snd (e 1)] := by
  change WithLp.toLp 2 ![z.fst,z.snd (e.toBasis 0),z.snd (e.toBasis 1)] = _
  rw [e.coe_toBasis]

theorem labelIso_zero (z : PhaseSpace θ) : labelIso e z 0 = z.fst := by rw [labelIso_apply]; rfl

theorem labelIso_succ (z : PhaseSpace θ) (i : Fin 2) : labelIso e z i.succ = z.snd (e i) := by
  rw [labelIso_apply]
  fin_cases i <;> rfl

end Iso

/-! ### Smooth bases near an angle -/

private def column (c : Initial.Local.Rotation.Index) (x : Space) (i : Fin 3) : Space :=
  euclideanOperator (frame c x) (axis i)

private theorem column_apply (c : Initial.Local.Rotation.Index) (x : Space) (i k : Fin 3) :
    column c x i k = frame c x k i := by
  change (frame c x).mulVec (axis i).ofLp k = _
  simp [Matrix.mulVec,dotProduct,axis]

private theorem column_inner {c : Initial.Local.Rotation.Index} {θ : Sphere} (h : θ ∈ patch 0 c)
    (i k : Fin 3) : ⟪column c θ.val i,column c θ.val k⟫ = if i = k then 1 else 0 := by
  have hs := congrFun (congrFun (frame_spec h).1 k) i
  rw [Matrix.mul_apply,Matrix.one_apply] at hs
  rw [PiLp.inner_apply]
  simp only [column_apply,eq_comm (a := i)]
  rw [← hs]
  exact Finset.sum_congr rfl fun _ _ => rfl

private theorem column_mem {c : Initial.Local.Rotation.Index} {θ : Sphere} (h : θ ∈ patch 0 c)
    (i : Fin 2) : column c θ.val i.castSucc ∈ planeAt θ := by
  rw [planeAt_eq,Submodule.mem_orthogonal_singleton_iff_inner_right]
  have h2 : θ.val = column c θ.val 2 := (frame_spec h).2.2.symm
  have hi := column_inner h 2 i.castSucc
  rw [← h2] at hi
  rw [hi,if_neg]
  fin_cases i <;> decide

private theorem exists_basis {c : Initial.Local.Rotation.Index} {θ : Sphere} (h : θ ∈ patch 0 c) :
    ∃ e : AngularBasis θ, ∀ i, (e i).val = column c θ.val i.castSucc := by
  let v : Fin 2 → planeAt θ := fun i => ⟨_,column_mem h i⟩
  have hv : Orthonormal ℝ v := orthonormal_iff_ite.mpr fun i k => by
    refine (column_inner h i.castSucc k.castSucc).trans ?_
    simp only [Fin.castSucc_inj]
  have hc : Fintype.card (Fin 2) = finrank ℝ (planeAt θ) := by simp [planeAt_finrank]
  let b := basisOfOrthonormalOfCardEqFinrank hv hc
  have hb : ⇑b = v := coe_basisOfOrthonormalOfCardEqFinrank hv hc
  refine ⟨b.toOrthonormalBasis (hb.symm ▸ hv),fun i => ?_⟩
  rw [Basis.coe_toOrthonormalBasis,hb]

/-- Near every angle there are orthonormal bases of the tangent planes depending smoothly on the
angle. -/
theorem exists_smoothFrame (θ : Sphere) : ∃ (O : Set Sphere)
    (e : ∀ θ : Sphere, AngularBasis θ), θ ∈ O ∧ SmoothFrame O e := by
  classical
  obtain ⟨c,hc⟩ := cover (by norm_num : (0:ℝ) ≤ 1/2) θ
  let b (ν : Sphere) : AngularBasis ν :=
    (stdOrthonormalBasis ℝ (planeAt ν)).reindex (finCongr (planeAt_finrank ν))
  let e (ν : Sphere) : AngularBasis ν := if h : ν ∈ patch 0 c then (exists_basis h).choose else b ν
  have he {ν : Sphere} (h : ν ∈ patch 0 c) (i : Fin 2) :
      (e ν i).val = column c ν.val i.castSucc := by
    simp only [e,dif_pos h]
    exact (exists_basis h).choose_spec i
  refine ⟨patch 0 c,e,hc,open_patch 0 c,fun i => ?_⟩
  refine ContMDiffOn.congr (f := fun ν : Sphere => column c ν.val i.castSucc) ?_
    fun ν hν => he hν i
  intro ν hν
  have hs : ContDiffAt ℝ ∞ (fun x : Space => column c x i.castSucc) ν.val := by
    refine contDiffAt_euclidean.mpr fun k => ?_
    simp only [column_apply]
    exact frame_smooth (positive hν) k i.castSucc
  have hv : ContMDiffAt (𝓡 2) 𝓘(ℝ,Space) ∞ (Subtype.val : Sphere → Space) ν :=
    contMDiff_coe_sphere.contMDiffAt
  exact (hs.contMDiffAt.comp ν hv).contMDiffWithinAt

end Curvature.Optical.NormalizedPhase
