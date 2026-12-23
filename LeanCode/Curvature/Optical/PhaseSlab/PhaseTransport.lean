import Curvature.Optical.PhaseSlab.PhaseValues

/-!
# Angular phase values along the rays and for the opposite sign

The last two parts of `st:geometry-scope:phase-values`. Along `r ↦ Ψ(r,x')`, with time vector `nL`,
the covector `d_ωu` has derivative zero and the Hessian `∇^σd_ωu` has derivative `nb⁻¹G`. The mean
value inequality in the Hilbert-Schmidt norm and `n ≤ 1` give the bound. The phase `ũ = -u` with
`b̃ = -(Tũ)⁻¹` and `Ñ = b̃∇ũ` has the same lapse, normal and Gram form.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.PhaseSlab

open Angular (Sphere Space planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)
open ClosedData (coords)
open Dispersive (angularD)
open Slab (side coord)

section Along

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "𝓢" => 𝓘(ℝ,E)

omit [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem deriv_fixed {f : ℝ → E} {A : E →L[ℝ] E} {v : E} {I : Set ℝ} {t : ℝ} (hv : A v = v)
    (h : HasFDerivWithinAt f (A.comp (ContinuousLinearMap.toSpanSingleton ℝ v)) I t) :
    HasDerivWithinAt f v I t := by
  refine h.hasDerivWithinAt.congr_deriv ?_
  change A ((1:ℝ) • v) = v
  rw [one_smul,hv]

/-- The derivative of a smooth function along a curve which moves with time. -/
theorem hasDeriv_along {f : ℝ × M → ℝ} (hf : SmoothFunction J E f) {c : ℝ → M} {t : ℝ}
    (ht : t ∈ J.carrier) {v : E} (hc : HasMFDerivWithinAt 𝓘(ℝ,ℝ) 𝓢 c J.carrier t
      (ContinuousLinearMap.toSpanSingleton ℝ (show E from v))) :
    HasDerivWithinAt (fun r => f (r,c r)) (diff J f (t,c t) ((1:ℝ),v)) J.carrier t := by
  let χ := preferred (E := E) (t,c t)
  have hχ : χ ∈ maximalAtlas 𝓢 ∞ M := preferred_atlas (t,c t)
  have hx : c t ∈ χ.source := preferred_source (E := E) (t,c t)
  have h1 : HasMFDerivWithinAt 𝓘(ℝ,ℝ) 𝓢 (χ ∘ c) J.carrier t
      ((mfderiv 𝓢 𝓢 χ (c t) : E →L[ℝ] E).comp (ContinuousLinearMap.toSpanSingleton ℝ v)) :=
    ((contMDiffAt_of_mem_maximalAtlas hχ hx).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt t hc
  have hv : (mfderiv 𝓢 𝓢 χ (c t) : E →L[ℝ] E) v = v :=
    congrArg Prod.snd (frame_preferred (E := E) (t,c t) ((0:ℝ),v))
  have h2 : HasDerivWithinAt (χ ∘ c) v J.carrier t := deriv_fixed hv h1.hasFDerivWithinAt
  have h3 : HasFDerivWithinAt (coord χ f) (diff J f (t,c t)) (side J.carrier E) (t,χ (c t)) :=
    (differentiable_preferred (E := E) hf (p := (t,c t)) ht).hasFDerivWithinAt
  have h4 := h3.comp_hasDerivWithinAt (f := fun r => (r,χ (c r))) t
    ((hasDerivWithinAt_id t J.carrier).prodMk h2) fun r hr => ⟨hr,mem_univ _⟩
  refine h4.congr_of_eventuallyEq_of_mem ?_ ht
  filter_upwards [hc.continuousWithinAt.eventually (χ.open_source.eventually_mem hx)] with r hr
  change f (r,c r) = f (r,χ.symm (χ (c r)))
  rw [χ.left_inv hr]

end Along

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {D : NormalSlab J E M}
    {P : PositivePhase D (EuclideanSpace ℝ (Fin 2)) (univ : Set Sphere)} {θ : Sphere}

local notation "𝓢" => 𝓘(ℝ,E)
local notation "HS" => EuclideanSpace ℝ (Fin 2 × Fin 2)

/-- The components of a bilinear form on the plane in the fixed orthonormal basis. -/
def components (B : planeAt θ →L[ℝ] planeAt θ →L[ℝ] ℝ) : HS :=
  WithLp.toLp 2 fun i => B (planeBasis θ i.1) (planeBasis θ i.2)

/-- Their Euclidean norm is the Hilbert-Schmidt length. -/
theorem norm_components (B : planeAt θ →L[ℝ] planeAt θ →L[ℝ] ℝ) :
    ‖components B‖ = length₂ (ContinuousLinearMap.mul ℝ ℝ) B := by
  rw [EuclideanSpace.norm_eq,Fintype.sum_prod_type]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_)
  rw [Real.norm_eq_abs,sq_abs,sq]
  rfl

section Rays

variable {t₀ s t : ℝ} (R : RayDiffeo P t₀ s θ) (ht : t ∈ J.carrier) {x : M}
    (hx : x ∈ cut P t₀ s θ)
include ht hx

/-- The derivative of a function in the parameters of `Ψ` is `n·L`. -/
theorem RayDiffeo.hasDeriv {f : ℝ × M → ℝ} (hf : SmoothFunction J E f) :
    HasDerivWithinAt (fun r => f (r,R.flow (r,x)))
      (D.n (t,R.flow (t,x)) * diff J f (t,R.flow (t,x)) (P.L (t,R.flow (t,x)) θ)) J.carrier t := by
  refine (hasDeriv_along hf ht (R.velocity t ht x hx)).congr_deriv ?_
  rw [ray_vector P ht θ,map_smul,smul_eq_mul]

variable (ht₀ : t₀ ∈ J.carrier)
include ht₀

/-- `d_ωu(Ψ(t,x')) = d_ωu(x')`. -/
theorem angular_transport : angularD (fun ν => P.phase ν (t,R.flow (t,x))) θ =
    angularD (fun ν => P.phase ν (t₀,x)) θ := by
  ext a
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun r hr => R.hasDeriv hr hx (smooth_angular P θ a))
    (fun r hr => by
      have h0 := outgoing_angular P (p := (r,R.flow (r,x))) (θ := θ) hr a
      change ‖_ * diff J (angularValue P θ a) _ _‖ ≤ 0
      rw [h0,mul_zero,norm_zero]) J.connected.convex ht₀ ht
  rw [zero_mul,norm_le_zero_iff,sub_eq_zero] at h
  exact h.trans (by rw [R.initial x hx])

/-- `|∇^σd_ωu(Ψ(t,x')) - ∇^σd_ωu(x')| ≤ |t-t₀| sup b⁻¹|G|` with the supremum over the null
hypersurface. The product is zero at `t = t₀` also if the supremum is infinite. -/
theorem hessian_transport (hn : ∀ t ∈ J.carrier, ∀ x, D.n (t,x) ≤ 1) :
    ENNReal.ofReal (length₂ (ContinuousLinearMap.mul ℝ ℝ)
      (roundH (fun ν => P.phase ν (t,R.flow (t,x))) θ - roundH (fun ν => P.phase ν (t₀,x)) θ)) ≤
    ENNReal.ofReal |t - t₀| * ⨆ q ∈ sheet P s θ,
      ENNReal.ofReal ((P.b q θ)⁻¹ * length₂ (ContinuousLinearMap.mul ℝ ℝ) (normalG P q θ)) := by
  let c := fun r => (r,R.flow (r,x))
  have hc (r) (hr : r ∈ J.carrier) : c r ∈ sheet P s θ := ⟨hr,R.maps r hr x hx⟩
  let h := fun r => components (roundH (fun ν => P.phase ν (c r)) θ)
  have h0 : roundH (fun ν => P.phase ν (t₀,x)) θ = roundH (fun ν => P.phase ν (c t₀)) θ := by
    change _ = roundH (fun ν => P.phase ν (t₀,R.flow (t₀,x))) θ
    rw [R.initial x hx]
  have hl : length₂ (ContinuousLinearMap.mul ℝ ℝ)
      (roundH (fun ν => P.phase ν (t,R.flow (t,x))) θ - roundH (fun ν => P.phase ν (t₀,x)) θ) =
      ‖h t - h t₀‖ := by
    rw [h0,← norm_components]
    rfl
  have hd (r) (hr : r ∈ J.carrier) : HasDerivWithinAt h
      ((D.n (c r) * (P.b (c r) θ)⁻¹) • components (normalG P (c r) θ)) J.carrier r := by
    have hF : HasFDerivWithinAt h (ContinuousLinearMap.toSpanSingleton ℝ
        ((D.n (c r) * (P.b (c r) θ)⁻¹) • components (normalG P (c r) θ))) J.carrier r := by
      refine hasFDerivWithinAt_euclidean.mpr fun i => ?_
      refine ((R.hasDeriv hr hx (smooth_hessian P θ (planeBasis θ i.1) (planeBasis θ i.2))
        ).hasFDerivWithinAt).congr_fderiv ?_
      ext
      have he := outgoing_hess P (p := c r) (θ := θ) hr (planeBasis θ i.1) (planeBasis θ i.2)
      change (1:ℝ) • (D.n (c r) * diff J (angularHess P θ (planeBasis θ i.1) (planeBasis θ i.2))
        (c r) (P.L (c r) θ)) = ((1:ℝ) • (D.n (c r) * (P.b (c r) θ)⁻¹) •
          components (normalG P (c r) θ)) i
      rw [he,one_smul,one_smul]
      change _ = D.n (c r) * (P.b (c r) θ)⁻¹ * normalG P (c r) θ _ _
      ring
    exact hF.hasDerivWithinAt.congr_deriv (one_smul ℝ _)
  have hG (r) (hr : r ∈ J.carrier) :
      ‖(D.n (c r) * (P.b (c r) θ)⁻¹) • components (normalG P (c r) θ)‖ ≤
        (P.b (c r) θ)⁻¹ * length₂ (ContinuousLinearMap.mul ℝ ℝ) (normalG P (c r) θ) := by
    have hb := inv_pos.mpr (P.b_pos (p := c r) hr (mem_univ θ))
    have hp := D.positive r hr (R.flow (r,x))
    rw [norm_smul,norm_components,Real.norm_of_nonneg (mul_pos hp hb).le,mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg hb.le (Real.sqrt_nonneg _)) (hn r hr _)
  rw [hl]
  by_cases he : t = t₀
  · rw [he,sub_self,norm_zero,ENNReal.ofReal_zero]
    exact zero_le
  by_cases hs : (⨆ q ∈ sheet P s θ, ENNReal.ofReal
      ((P.b q θ)⁻¹ * length₂ (ContinuousLinearMap.mul ℝ ℝ) (normalG P q θ))) = ⊤
  · rw [hs,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr he))).ne']
    exact le_top
  have hC (r) (hr : r ∈ J.carrier) :
      ‖(D.n (c r) * (P.b (c r) θ)⁻¹) • components (normalG P (c r) θ)‖ ≤
        (⨆ q ∈ sheet P s θ, ENNReal.ofReal
          ((P.b q θ)⁻¹ * length₂ (ContinuousLinearMap.mul ℝ ℝ) (normalG P q θ))).toReal := by
    refine (hG r hr).trans ((ENNReal.ofReal_le_iff_le_toReal hs).mp ?_)
    exact le_iSup₂_of_le (c r) (hc r hr) le_rfl
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hC J.connected.convex ht₀ ht
  refine (ENNReal.ofReal_le_ofReal hm).trans_eq ?_
  rw [mul_comm,ENNReal.ofReal_mul (norm_nonneg _),ENNReal.ofReal_toReal hs,Real.norm_eq_abs]

end Rays

/-! ### The opposite sign -/

section Signed

theorem angularD_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Sphere → F)
    (θ : Sphere) : angularD (fun ν => -f ν) θ = -angularD f θ := by
  ext v
  obtain ⟨u,rfl⟩ := (Angular.identifyPlane θ).surjective v
  rw [neg_apply,Dispersive.angularD_apply,Dispersive.angularD_apply]
  exact DFunLike.congr_fun (mfderiv_neg (I := 𝓡 2) (f := f) (x := θ)) u

theorem roundH_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Sphere → F)
    (θ : Sphere) : roundH (fun ν => -f ν) θ = -roundH f θ := by
  have h1 : fderiv ℝ ((fun ν => -f ν) ∘ Initial.Coercivity.radial) =
      fun y => -fderiv ℝ (f ∘ Initial.Coercivity.radial) y :=
    funext fun y => fderiv_fun_neg (f := f ∘ Initial.Coercivity.radial)
  ext v e
  rw [neg_apply,neg_apply,roundH_apply,roundH_apply,Initial.AngularChain.H,
    Initial.AngularChain.H,h1,fderiv_fun_neg]
  simp only [neg_apply]
  abel

variable (D)

/-- `b̃ = -(Tũ)⁻¹`. -/
def signedLapse (u : ℝ × M → Sphere → ℝ) (p : ℝ × M) (θ : Sphere) : ℝ :=
  -(D.rate p fun q => u q θ)⁻¹

/-- `Ñ = b̃∇ũ`. -/
def signedNormal (u : ℝ × M → Sphere → ℝ) (p : ℝ × M) (θ : Sphere) : E :=
  signedLapse D u p θ • D.grad p fun q => u q θ

/-- `L̃ = T + Ñ`. -/
def signedL (u : ℝ × M → Sphere → ℝ) (p : ℝ × M) (θ : Sphere) : ℝ × E :=
  D.T p + ((0:ℝ),signedNormal D u p θ)

/-- `G̃(v,w) = g(d_ωÑ[v],d_ωÑ[w])`. -/
def signedGram (u : ℝ × M → Sphere → ℝ) (p : ℝ × M) (θ : Sphere) :
    planeAt θ →L[ℝ] planeAt θ →L[ℝ] ℝ :=
  (D.slice p).bilinearComp (angularD (signedNormal D u p) θ) (angularD (signedNormal D u p) θ)

variable {D} (P) {p : ℝ × M}

/-- The opposite phase `ũ = -u`. -/
def opposite (q : ℝ × M) (ν : Sphere) : ℝ := -P.phase ν q

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem opposite_first (p : ℝ × M) (θ : Sphere) :
    (D.rate p fun q => opposite P q θ) = -(P.b p θ)⁻¹ ∧
      (D.grad p fun q => opposite P q θ) = -P.gradU p θ := by
  constructor
  · have h : derivWithin (fun r => opposite P (r,p.2) θ) J.carrier p.1 =
        -derivWithin (fun r => P.phase θ (r,p.2)) J.carrier p.1 := derivWithin.fun_neg
    rw [PositivePhase.b,inv_inv,NormalSlab.rate,NormalSlab.rate,h,mul_neg]
  · change (D.h p.1 p.2).inverse (mvfderiv 𝓢 (-fun x => P.phase θ (p.1,x)) p.2) = _
    rw [mvfderiv_neg,map_neg]
    rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The opposite phase is a phase of the other sign with the same lapse, normal, null vector and
Gram form. -/
theorem opposite_fields (hp : p.1 ∈ J.carrier) (θ : Sphere) :
    (D.rate p fun q => opposite P q θ) < 0 ∧
    (D.rate p fun q => opposite P q θ)^2 = D.slice p (D.grad p fun q => opposite P q θ)
      (D.grad p fun q => opposite P q θ) ∧
    signedLapse D (opposite P) p θ = P.b p θ ∧
    signedNormal D (opposite P) p θ = normal P p θ ∧
    signedL D (opposite P) p θ = P.L p θ ∧
    signedGram D (opposite P) p θ = normalG P p θ := by
  have hb := P.b_pos hp (mem_univ θ)
  obtain ⟨h1,h2⟩ := opposite_first P p θ
  have h3 (ν : Sphere) : signedLapse D (opposite P) p ν = P.b p ν := by
    rw [signedLapse,(opposite_first P p ν).1,inv_neg,inv_inv,neg_neg]
  have h4 : signedNormal D (opposite P) p = fun ν => normal P p ν := funext fun ν => by
    rw [signedNormal,h3,(opposite_first P p ν).2,smul_neg]
    rfl
  refine ⟨?_,?_,h3 θ,congrFun h4 θ,?_,?_⟩
  · rw [h1]
    exact neg_neg_of_pos (inv_pos.mpr hb)
  · rw [h1,h2,neg_sq,map_neg,map_neg,neg_apply,neg_neg]
    exact (congrArg (· ^ 2) (inv_inv _)).trans (P.rate_sq hp (mem_univ θ))
  · rw [signedL,congrFun h4 θ]
    rfl
  · rw [signedGram,h4]
    rfl

/-- `L̃(d_aũ) = 0` and `L̃((∇^σd_ωũ)_ac) = -b⁻¹G_ac`. -/
theorem opposite_transport (hp : p.1 ∈ J.carrier) (θ : Sphere) (a c : planeAt θ) :
    diff J (fun q => angularD (fun ν => opposite P q ν) θ a) p (P.L p θ) = 0 ∧
    diff J (fun q => roundH (fun ν => opposite P q ν) θ a c) p (P.L p θ) =
      -((P.b p θ)⁻¹ * normalG P p θ a c) := by
  have hs := side_unique J E (coords (chartAt E p.2) p) ⟨hp,mem_univ _⟩
  have hd (f : ℝ × M → ℝ) : diff (E := E) J (fun q => -f q) p = -diff J f p :=
    fderivWithin_fun_neg hs
  have h1 : (fun q => angularD (fun ν => opposite P q ν) θ a) = fun q => -angularValue P θ a q :=
    funext fun q => by
      change angularD (fun ν => -P.phase ν q) θ a = _
      rw [angularD_neg]
      rfl
  have h2 : (fun q => roundH (fun ν => opposite P q ν) θ a c) = fun q => -angularHess P θ a c q :=
    funext fun q => by
      change roundH (fun ν => -P.phase ν q) θ a c = _
      rw [roundH_neg]
      rfl
  rw [h1,h2,hd,hd,neg_apply,neg_apply,outgoing_angular P hp a,outgoing_hess P hp a c,neg_zero]
  exact ⟨rfl,rfl⟩

end Signed

end Curvature.Optical.PhaseSlab
