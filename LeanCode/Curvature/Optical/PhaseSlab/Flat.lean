import Curvature.Optical.PhaseSlab.AngularSplit
import Curvature.Optical.PhaseSlab.RoundHessian

/-!
# The flat model of the angular geometry

Remark `st:geometry-scope:flat`. On the Minkowski slab `-dt² + |dx|²` with `u = t + x·ω` one has
`∇u = ω`, `Tu = 1`, `b = 1` and `N = -ω`. The angular derivatives of `N` are those of the
inclusion of the sphere, so `A = -id`, `G = σ`, `B = -σN` and `C = H = R = 0`. The length of `B`
is the constant `√2`, and every section is a Euclidean plane of infinite area.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.PhaseSlab.Flat

open Angular (Sphere Space planeAt ChartPlane)
open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)
open Dispersive (angularD)
open Slab (side coord Germ)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)
local notation "std" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "𝓢" => 𝓘(ℝ,Space)

section Constant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem koszul_zero : Chart.koszul (0 : Lin E (Lin E (Lin E ℝ))) = 0 :=
  ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext
    fun w => by simp [Chart.koszul]

/-- The Ricci form of a constant metric vanishes. -/
theorem ricci_const [FiniteDimensional ℝ E] {g : E → Form E} {G : Form E} {x : E}
    (he : g =ᶠ[𝓝 x] fun _ => G) : Chart.ricci g x = 0 := by
  have hc : Chart.christoffel g =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [eventually_eventually_nhds.mpr he] with y hy
    have hy' : g =ᶠ[𝓝 y] fun _ => G := hy
    rw [Chart.christoffel,hy'.fderiv_eq,fderiv_fun_const,Pi.zero_apply,koszul_zero,
      ContinuousLinearMap.comp_zero]
  have h0 : Chart.curvatureOp (Chart.christoffel g) x = 0 := by
    ext u v w
    rw [Chart.curvatureOp_apply,hc.eq_of_nhds,hc.fderiv_eq,fderiv_fun_const]
    simp
  ext u v
  rw [Chart.ricci_apply,Chart.ricciEnd,h0]
  simp

end Constant

variable {t₀ t₁ : ℝ}

section Slab

variable (h : t₀ < t₁)

private theorem const_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (I : Set ℝ)
    (a : F) : Slab.Smooth I (fun _ : ℝ × Space => a) := fun z _ =>
  Slab.germ_iff.mpr ⟨univ,fun _ => a,isOpen_univ,mem_univ z,contDiffOn_const,fun _ _ => rfl⟩

/-- The Minkowski slab over `[t₀,t₁]`, with lapse one and Euclidean slices. -/
def slab : NormalSlab (Time.Domain.closedInterval h) Space Space :=
  .ofSpace (by simp) (fun _ => 1) (fun _ => innerSL ℝ) (const_smooth _ _) (const_smooth _ _)
    (fun _ _ => one_pos) (fun _ _ u v => real_inner_comm v u)
    fun _ _ _ hv => real_inner_self_pos.mpr hv

theorem slab_n (p : ℝ × Space) : (slab h).n p = 1 := rfl

theorem slab_slice (p : ℝ × Space) : (slab h).slice p = innerSL ℝ := rfl

variable {p : ℝ × Space} (θ : Sphere)

theorem rate_eq (hp : p.1 ∈ Icc t₀ t₁) :
    (slab h).rate p (fun q => q.1 + ⟪q.2,(θ : Space)⟫) = 1 := by
  have hd : HasDerivWithinAt (fun s : ℝ => s + ⟪p.2,(θ : Space)⟫) 1 (Icc t₀ t₁) p.1 :=
    (hasDerivWithinAt_id _ _).add_const _
  change (1:ℝ)⁻¹ * derivWithin (fun s : ℝ => s + ⟪p.2,(θ : Space)⟫) (Icc t₀ t₁) p.1 = 1
  rw [hd.derivWithin (uniqueDiffOn_Icc h _ hp),inv_one,one_mul]

theorem grad_eq (hp : p.1 ∈ Icc t₀ t₁) :
    (slab h).grad p (fun q => q.1 + ⟪q.2,(θ : Space)⟫) = θ := by
  refine ext_inner_right ℝ fun v => ?_
  have hg : ⟪(slab h).grad p (fun q => q.1 + ⟪q.2,(θ : Space)⟫),v⟫ =
      mfderiv 𝓢 𝓘(ℝ,ℝ) (fun x : Space => p.1 + ⟪x,(θ : Space)⟫) p.2 v :=
    (slab h).grad_pair hp (fun q => q.1 + ⟪q.2,(θ : Space)⟫) v
  have hd : HasFDerivAt (fun x : Space => p.1 + ⟪x,(θ : Space)⟫) (innerSL ℝ (θ : Space)) p.2 := by
    refine (((innerSL ℝ (θ : Space)).hasFDerivAt (x := p.2)).const_add p.1).congr_of_eventuallyEq
      (.of_forall fun x => ?_)
    change p.1 + ⟪x,(θ : Space)⟫ = p.1 + ⟪(θ : Space),x⟫
    rw [real_inner_comm]
  rw [hg,mfderiv_eq_fderiv,hd.fderiv]
  rfl

/-- The phase `u(t,x,ω) = t + x·ω`. -/
def phase : PositivePhase (slab h) ChartPlane (univ : Set Sphere) where
  isOpen := isOpen_univ
  u := fun q => q.1 + ⟪q.2.1,(q.2.2 : Space)⟫
  smooth := fun χ hχ ψ hψ t _ x hx θ hθ => by
    refine Slab.germ_iff.mpr ⟨univ ×ˢ (χ.target ×ˢ ψ.target),_,
      isOpen_univ.prod (χ.open_target.prod ψ.open_target),
      ⟨mem_univ _,χ.map_source hx,ψ.map_source hθ.1⟩,?_,fun _ _ => rfl⟩
    have h₁ : ContDiffOn ℝ ∞ χ.symm χ.target :=
      contMDiffOn_iff_contDiffOn.mp (contMDiffOn_symm_of_mem_maximalAtlas hχ)
    have h₂ : ContDiffOn ℝ ∞ (fun y => (ψ.symm y : Space)) ψ.target :=
      Initial.RoundConnection.smooth_position hψ
    exact contDiffOn_fst.add ((h₁.comp contDiffOn_snd.fst fun _ hz => hz.2.1).inner ℝ
      (h₂.comp contDiffOn_snd.snd fun _ hz => hz.2.2))
  equation := fun p hp θ _ => by
    rw [rate_eq h θ hp,grad_eq h θ hp]
    change 1 = √⟪(θ : Space),(θ : Space)⟫
    rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,Real.sqrt_one]
  positive := fun p hp θ _ => by rw [rate_eq h θ hp]; exact one_pos

theorem phase_apply (t : ℝ) (x : Space) : (phase h).u (t,x,θ) = t + ⟪x,(θ : Space)⟫ := rfl

/-- `Tu = 1`, `∇u = ω`, `b = 1` and `N = -ω`. -/
theorem flat_normal (hp : p.1 ∈ Icc t₀ t₁) :
    (slab h).rate p ((phase h).phase θ) = 1 ∧ (phase h).gradU p θ = θ ∧ (phase h).b p θ = 1 ∧
      normal (phase h) p θ = -(θ : Space) := by
  have h₁ : (slab h).rate p ((phase h).phase θ) = 1 := rate_eq h θ hp
  have h₂ : (phase h).gradU p θ = θ := grad_eq h θ hp
  have h₃ : (phase h).b p θ = 1 := by rw [PositivePhase.b,h₁,inv_one]
  exact ⟨h₁,h₂,h₃,by rw [normal,h₂,h₃,one_smul]⟩

private theorem normal_fun (hp : p.1 ∈ Icc t₀ t₁) :
    (fun ν => normal (phase h) p ν) = fun ν : Sphere => (-ContinuousLinearMap.id ℝ Space) (ν : Space) :=
  funext fun ν => (flat_normal h ν hp).2.2.2

variable {θ}

/-- `A[v] = -v`. -/
theorem flat_normalD (hp : p.1 ∈ Icc t₀ t₁) (v : planeAt θ) :
    normalD (phase h) p θ v = -(v : Space) := by
  rw [normalD,normal_fun h hp,angularD_clm _ (position_smooth θ),angularD_position]
  rfl

/-- `B_ab = -σ_ab N`. -/
theorem flat_normalH (hp : p.1 ∈ Icc t₀ t₁) (v w : planeAt θ) :
    normalH (phase h) p θ v w = -(⟪v,w⟫ • normal (phase h) p θ) := by
  rw [normalH,normal_fun h hp,roundH_clm _ (position_smooth θ),roundH_position,
    (flat_normal h θ hp).2.2.2,smul_neg]
  rfl

/-- `G = σ`. -/
theorem flat_normalG (hp : p.1 ∈ Icc t₀ t₁) : normalG (phase h) p θ = round θ := by
  ext v w
  rw [normalG_apply,flat_normalD h hp,flat_normalD h hp]
  change ⟪-(v : Space),-(w : Space)⟫ = ⟪(v : Space),(w : Space)⟫
  rw [inner_neg_neg]

/-- `C = H = R = 0`. -/
theorem flat_zero (hp : p.1 ∈ Icc t₀ t₁) :
    normalC (phase h) p θ = 0 ∧ normalE (phase h) p θ = 0 ∧ normalR (phase h) p θ = 0 := by
  refine ⟨?_,?_,?_⟩
  · ext1 v
    ext1 w
    rw [normalC_apply,flat_normalH h hp,map_neg,map_smul,projN_apply,
      normal_unit (phase h) hp (mem_univ θ),one_smul,sub_self,smul_zero,neg_zero]
    rfl
  · rw [normalE,flat_normalG h hp]
    exact sub_self (round θ)
  · ext1 v
    ext1 w
    rw [normalR_apply,flat_normalH h hp,neg_add_cancel]
    rfl

/-- `|B|² = 2`. -/
theorem flat_length (hp : p.1 ∈ Icc t₀ t₁) :
    length₂ ((slab h).slice p) (normalH (phase h) p θ) = √2 := by
  have hu := normal_unit (phase h) (p := p) hp (mem_univ θ)
  have ho (a c) : ⟪planeBasis θ a,planeBasis θ c⟫ = if a = c then (1:ℝ) else 0 :=
    orthonormal_iff_ite.mp (planeBasis θ).orthonormal a c
  refine congrArg Real.sqrt ?_
  have he (a c) : (slab h).slice p (normalH (phase h) p θ (planeBasis θ a) (planeBasis θ c))
      (normalH (phase h) p θ (planeBasis θ a) (planeBasis θ c)) = if a = c then 1 else 0 := by
    rw [flat_normalH h hp,ho,map_neg,map_neg,neg_apply,neg_neg,map_smul,map_smul,smul_apply,hu]
    split_ifs <;> simp
  simp [he]

end Slab

end Curvature.Optical.PhaseSlab.Flat
