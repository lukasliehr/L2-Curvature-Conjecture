import Curvature.Optical.Buffer.Angular.ShearHessian
import Curvature.Optical.Buffer.ExteriorJets

/-!
# Lengths of spatial tensors in the prepared frame

For `st:fd115-1:exterior-shear`, `st:a19-angular-symbol:global` and `st:a19-angular-heat:one-forms`.
The observer length of a tensor which vanishes on T is the square sum over the slice frame. The
operator norms of the Cartesian derivatives are bounded by their square sums, and a map of the
sphere with `|df| ≤ K` has increments at most `K(π/2)|ω-ν|`.
-/

open Filter Module Set Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)
open Dispersive (angularD)
open Initial.Cap.Outer (lift)
open Initial.Coercivity (radial radial_unit)
open MassiveShear (chi_screen screen_tensor)
open PhaseSlab (length₁ planeBasis)
open Sobolev (axis)

section Norms

/-- The operator norm is bounded by the square sum of the columns. -/
theorem opNorm_le_columns {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (b : OrthonormalBasis ι ℝ E)
    (L : E →L[ℝ] F) : ‖L‖ ≤ √(∑ i, ‖L (b i)‖ ^ 2) := by
  refine L.opNorm_le_bound (Real.sqrt_nonneg _) fun v => ?_
  have h : L v = ∑ i, b.repr v i • L (b i) := by
    conv_lhs => rw [← b.sum_repr v,map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul L _ _
  rw [h]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
  rw [← EuclideanSpace.norm_eq,b.repr.norm_map,mul_comm]

/-- The operator norm of a form is bounded by the Euclidean length of its matrix. -/
theorem form_le_matrix (F : Form Space) : ‖F‖ ≤ ‖coefMatrix F‖ := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  refine (opNorm_le_columns b F).trans (Real.sqrt_le_iff.mpr ⟨norm_nonneg _,?_⟩)
  rw [frobenius_norm_sq]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (opNorm_le_columns b (F (b i))) 2).trans_eq ?_
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.norm_eq_abs,sq_abs,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_apply]
  rfl

/-- The operator norm of the differential is bounded by the first Cartesian derivatives. -/
theorem fderiv_le_partials {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : Space → V)
    (x : Space) : ‖fderiv ℝ f x‖ ≤ cartesianPartials 1 f x := by
  refine (opNorm_le_columns (EuclideanSpace.basisFun (Fin 3) ℝ) _).trans_eq ?_
  rw [cartesianPartials_one]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  rw [EuclideanSpace.basisFun_apply]
  rfl

/-- The differential of a field of forms, through the matrix of the form. -/
theorem fderiv_form_le {g : Space → Form Space} {x : Space} (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ g x‖ ≤ cartesianPartials 1 (fun y => coefMatrix (g y)) x := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let L : Form Space →L[ℝ] NormalData.Mat := LinearMap.toContinuousLinearMap coefLinear
  have h : fderiv ℝ (fun y => coefMatrix (g y)) x = L.comp (fderiv ℝ g x) :=
    (L.hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  refine (opNorm_le_columns b _).trans ?_
  rw [cartesianPartials_one]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  have h₁ : coefMatrix (fderiv ℝ g x (b i)) = fderiv ℝ (fun y => coefMatrix (g y)) x (axis i) := by
    rw [EuclideanSpace.basisFun_apply]
    exact (DFunLike.congr_fun h (axis i)).symm
  exact (pow_le_pow_left₀ (norm_nonneg _) (form_le_matrix _) 2).trans_eq
    (congrArg (fun M : NormalData.Mat => ‖M‖ ^ 2) h₁)

/-- The operator norm on a tangent plane is bounded by the Hilbert length. -/
theorem angular_le_length {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : V →L[ℝ] V →L[ℝ] ℝ} (hg : ∀ x, g x x = ‖x‖ ^ 2) {θ : Sphere} (A : planeAt θ →L[ℝ] V) :
    ‖A‖ ≤ length₁ g A := by
  refine (opNorm_le_columns (planeBasis θ) A).trans_eq (congrArg Real.sqrt ?_)
  exact Finset.sum_congr rfl fun a _ => (hg _).symm

/-- A map of the sphere with `|df| ≤ K` has increments at most `K(π/2)|θ-ν|`. -/
theorem sphere_increment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : Sphere → E} (hf : ContMDiff (𝓡 2) 𝓘(ℝ,E) ∞ f) {K : ℝ}
    (hK₀ : 0 ≤ K) (hK : ∀ w, ‖angularD f w‖ ≤ K) (θ ν : Sphere) :
    ‖f θ - f ν‖ ≤ K * (π/2 * ‖θ.val - ν.val‖) := by
  have h₁ := Initial.RoundCaps.increment (hf.of_le (by simp)) (K := K) (fun w => by
    have he : Initial.RoundCaps.differential f w = angularD f w :=
      ContinuousLinearMap.ext fun e => (PhaseSlab.angularD_radial hf.contMDiffAt e).symm
    rw [he]
    exact hK w) ν θ
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ hK₀)
  have h₂ := Initial.RoundCaps.dist_le ν θ
  rwa [Subtype.dist_eq,dist_eq_norm] at h₂

/-- A spatial derivative of a smooth family is smooth in the angle. -/
theorem partial_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Space × Sphere → V}
    (hF : ContDiffOn ℝ ∞ (lift F) ((univ : Set Space) ×ˢ ({0} : Set Space)ᶜ)) (x u : Space) :
    ContMDiff (𝓡 2) 𝓘(ℝ,V) ∞ fun ν : Sphere => fderiv ℝ (fun y => F (y,ν)) x u := by
  have hs : IsOpen ((univ : Set Space) ×ˢ ({0} : Set Space)ᶜ) :=
    isOpen_univ.prod isClosed_singleton.isOpen_compl
  have hm (ν : Sphere) : (x,ν.val) ∈ (univ : Set Space) ×ˢ ({0} : Set Space)ᶜ :=
    ⟨mem_univ _,mem_compl_singleton_iff.mpr (ne_zero_of_mem_unit_sphere ν)⟩
  let g : Space → V := fun z => fderiv ℝ (lift F) (x,z) (u,0)
  have h₁ (ν : Sphere) : fderiv ℝ (fun y => F (y,ν)) x u = g ν.val := by
    have h₂ : (fun y => F (y,ν)) = lift F ∘ fun y => (y,ν.val) := funext fun y => by
      change F (y,ν) = F (y,radial ν.val)
      rw [radial_unit]
    have h₃ : HasFDerivAt (fun y : Space => (y,ν.val)) (ContinuousLinearMap.inl ℝ Space Space) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const ν.val x)
    have h₄ : DifferentiableAt ℝ (lift F) (x,ν.val) :=
      (hF.contDiffAt (hs.mem_nhds (hm ν))).differentiableAt (by simp)
    rw [h₂,(h₄.hasFDerivAt.comp x h₃).fderiv]
    rfl
  rw [show (fun ν : Sphere => fderiv ℝ (fun y => F (y,ν)) x u) = g ∘ fun ν : Sphere => ν.val from
    funext h₁]
  intro ν
  have hg : ContDiffAt ℝ ∞ g ν.val := by
    have h₂ : ContDiffAt ℝ ∞ (fderiv ℝ (lift F)) (x,ν.val) :=
      (hF.contDiffAt (hs.mem_nhds (hm ν))).fderiv_right (by simp)
    exact (h₂.comp ν.val (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const
  exact hg.contMDiffAt.comp ν (PhaseSlab.position_smooth ν)

end Norms

section Size

variable {J : Time.Domain} {D : NormalSlab J Space Space} (F : SliceFrame D) {p : ℝ × Space}
    (hp : p.1 ∈ J.carrier)
include hp

/-- The length of a form which vanishes on T, in the frame of the slices. -/
theorem SliceFrame.size_two_sq {A : Form (ℝ × Space)} (h₁ : A (D.T p) = 0)
    (h₂ : ∀ X, A X (D.T p) = 0) : PhaseSlab.size D p (two A) ^ 2 =
      ∑ i : Fin 3 × Fin 3, A ((0:ℝ),F.E i.1 p) ((0:ℝ),F.E i.2 p) ^ 2 := by
  obtain ⟨c,hc,ho⟩ := F.exists_basis_at hp
  obtain ⟨b,h₀,hs,hb⟩ := PhaseSlab.adapted_frame D hp ho
  rw [PhaseSlab.size_sq D hp hb]
  refine ((finTwoArrowEquiv (Fin 4)).sum_comp fun x => ‖A (b x.1) (b x.2)‖ ^ 2).trans ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fin.sum_univ_succ]
  have e₁ : ∑ j, ‖A (b 0) (b j)‖ ^ 2 = 0 := Finset.sum_eq_zero fun j _ => by
    rw [h₀,h₁]
    simp
  rw [e₁,zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ,h₀,h₂,norm_zero]
  simp only [hs,hc,Real.norm_eq_abs,sq_abs]
  ring

/-- The length of a covector which vanishes on T. -/
theorem SliceFrame.size_one_sq {α : Lin (ℝ × Space) ℝ} (h₁ : α (D.T p) = 0) :
    PhaseSlab.size D p (one α) ^ 2 = ∑ i, α ((0:ℝ),F.E i p) ^ 2 := by
  obtain ⟨c,hc,ho⟩ := F.exists_basis_at hp
  obtain ⟨b,h₀,hs,hb⟩ := PhaseSlab.adapted_frame D hp ho
  rw [PhaseSlab.size_sq D hp hb]
  refine ((Equiv.funUnique (Fin 1) (Fin 4)).sum_comp fun i => ‖α (b i)‖ ^ 2).trans ?_
  rw [Fin.sum_univ_succ,h₀,h₁,norm_zero]
  simp only [hs,hc,Real.norm_eq_abs,sq_abs]
  ring

/-- Bounds on the entries give the length up to the factor three. -/
theorem SliceFrame.size_two_le {A : Form (ℝ × Space)} (h₁ : A (D.T p) = 0)
    (h₂ : ∀ X, A X (D.T p) = 0) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i j, |A ((0:ℝ),F.E i p) ((0:ℝ),F.E j p)| ≤ K) :
    PhaseSlab.size D p (two A) ≤ 3 * K := by
  refine (sq_le_sq₀ (PhaseSlab.size_nonneg D _) (by positivity)).mp ?_
  rw [F.size_two_sq hp h₁ h₂]
  refine (Finset.sum_le_sum fun i _ => ?_).trans_eq (b := ∑ _ : Fin 3 × Fin 3, K^2) ?_
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i.1 i.2) 2
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring

omit F in
theorem chi_time (P : SpherePhase D) (θ : Sphere) : (P.jet p θ).chi (D.T p) = 0 ∧
    ∀ X, (P.jet p θ).chi X (D.T p) = 0 := by
  have hL := P.laws hp (mem_univ θ)
  have h : (P.jet p θ).proj (D.T p) = 0 := hL.proj_T
  refine ⟨ContinuousLinearMap.ext fun Y => ?_,fun X => ?_⟩
  · rw [Jet.chi_apply,h,map_zero,map_zero,zero_apply,zero_apply]
  · rw [Jet.chi_apply,h,map_zero]

end Size

namespace BufferSlab

variable {S Λ : ℝ} (B : BufferSlab S Λ) (F : SliceFrame B.slab) (θ ν : Sphere)

/-- `|χ_ω-χ_ν|` is the square sum of the increments of the nine entries. -/
theorem shear_size {q : ℝ × Space} (hq : q.1 ∈ Icc 0 S) :
    PhaseSlab.size B.slab q (two ((B.phase.jet q θ).chi - (B.phase.jet q ν).chi)) =
      √(∑ i : Fin 3 × Fin 3, (B.shearEntry F θ i.1 i.2 q - B.shearEntry F ν i.1 i.2 q) ^ 2) := by
  have h := chi_time (D := B.slab) hq B.phase
  rw [← Real.sqrt_sq (PhaseSlab.size_nonneg B.slab _)]
  refine congrArg Real.sqrt ((F.size_two_sq hq ?_ fun X => ?_).trans rfl)
  · rw [sub_apply,(h θ).1,(h ν).1,sub_zero]
  · rw [sub_apply,sub_apply,(h θ).2,(h ν).2,sub_zero]

theorem shearEntry_contDiff (i j : Fin 3) :
    ContDiffOn ℝ ∞ (B.shearEntry F θ i j) (Icc 0 S ×ˢ (univ : Set Space)) := by
  let c : Fin 2 → Fin 3 := ![i,j]
  exact function_contDiff (spatial_value_smooth
    (screen_tensor (chi_screen B.phase) (mem_univ θ)).smooth
      (Y := fun a => F.E (c a)) fun a => F.smooth (c a))

include F in
theorem shear_size_continuous : ContinuousOn (fun q => PhaseSlab.size B.slab q
    (two ((B.phase.jet q θ).chi - (B.phase.jet q ν).chi))) (Icc 0 S ×ˢ (univ : Set Space)) := by
  refine ContinuousOn.congr ?_ fun q hq => B.shear_size F θ ν hq.1
  exact (continuousOn_finsetSum _ fun i _ => (((B.shearEntry_contDiff F θ i.1 i.2).continuousOn.sub
    (B.shearEntry_contDiff F ν i.1 i.2).continuousOn).pow 2)).sqrt

end BufferSlab
end Curvature.Optical.Buffer
