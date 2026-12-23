import Curvature.Optical.AngularGeometry.SphereAngles
import Curvature.Optical.AngularGeometry.TensorLength
import Curvature.Optical.PhaseSlab.AngularSplit
import Curvature.Optical.PhaseSlab.Faces
import Curvature.Optical.PhaseSlab.Incoming
import Curvature.Optical.PhaseSlab.Norms
import Curvature.Optical.PhaseSlab.Regular
import Curvature.Optical.PhaseSlab.RoundHessian
import Curvature.Optical.PhaseSlab.Screen

/-!
# Normal product, phase and screen fields

Definition `st:xp-s115:phase-fields`. The coefficients χ, θ, k_P, ζ, κ, κ̄, δ̄ of the optical jet
are the ones defined by slice and spacetime derivatives of N, L and L̲. The amplitude is `c = b⁻¹τ`,
the field `U_v = Π(d_ωχ[v])Π` is the projected angular derivative of χ, and `J_ω` is the
differential of `q ↦ |q|N(p,q/|q|)`. The time and the phase are the first functions of a chart up to
the caps, and the squared norm on a face is the iterated integral over its sections.
-/

open Filter Set Manifold MeasureTheory IsManifold
open scoped ContDiff Manifold Topology ENNReal RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.PhaseSlab

open Angular (Space Sphere ChartPlane planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form)
open ClosedData (coords)
open Dispersive (angularD)
open Initial.CapArea (project)
open Initial.Coercivity (radial radial_smooth radial_unit)

section Cone

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Sphere → F}

theorem radial_scale {c : ℝ} (hc : 0 < c) (x : Space) : radial (c • x) = radial x := by
  by_cases hx : x = 0
  · rw [hx,smul_zero]
  · refine Subtype.ext ?_
    rw [radial,radial,dif_neg (smul_ne_zero hc.ne' hx),dif_neg hx]
    change ‖c • x‖⁻¹ • c • x = ‖x‖⁻¹ • x
    rw [norm_smul,Real.norm_of_nonneg hc.le,smul_smul,mul_inv,mul_assoc,mul_comm _ c,← mul_assoc,
      inv_mul_cancel₀ hc.ne',one_mul]

theorem norm_radial {x : Space} (hx : x ≠ 0) : ‖x‖ • (radial x : Space) = x := by
  rw [radial,dif_neg hx,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]

/-- The differential of `q ↦ |q|f(q/|q|)` at `q ≠ 0`. -/
theorem cone_deriv {q : Space} (hq : q ≠ 0)
    (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,F) ∞ f (radial q)) :
    HasFDerivAt (fun x : Space => ‖x‖ • f (radial x))
      ((angularD f (radial q)).comp (project (radial q)) +
        (innerSL ℝ (radial q : Space)).smulRight (f (radial q))) q := by
  obtain ⟨θ,hθ⟩ : ∃ θ, θ = radial q := ⟨_,rfl⟩
  rw [← hθ] at hf ⊢
  have h1 : ‖(θ : Space)‖ = 1 := norm_eq_of_mem_sphere θ
  have hg : HasFDerivAt (f ∘ radial) (fderiv ℝ (f ∘ radial) θ.val) θ.val :=
    ((Initial.AngularChain.extension hf).differentiableAt (by simp)).hasFDerivAt
  have hr : fderiv ℝ (f ∘ radial) θ.val θ.val = 0 := by
    have hl : HasDerivAt (fun s : ℝ => (1+s) • θ.val) θ.val 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_add 1).smul_const θ.val
    have h2 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (1+s) • θ.val) (0:ℝ)
      (by simpa using hg) hl
    refine h2.unique ((hasDerivAt_const (0:ℝ) (f θ)).congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with s hs
    change f (radial ((1+s) • θ.val)) = f θ
    rw [radial_scale (by linarith),radial_unit]
  have hd (z : Space) : fderiv ℝ (f ∘ radial) θ.val z = angularD f θ (project θ z) := by
    have h2 : z = (project θ z : Space) + ⟪θ.val,z⟫ • θ.val := by
      rw [Initial.Coercivity.project_apply]
      abel
    conv_lhs => rw [h2,map_add,map_smul,hr,smul_zero,add_zero]
    exact (angularD_radial hf _).symm
  have hn : HasFDerivAt (fun x : Space => ‖x‖) (innerSL ℝ θ.val) θ.val := by
    have h2 := (hasStrictFDerivAt_norm_sq θ.val).hasFDerivAt.sqrt (by rw [h1]; norm_num)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h2
    exact h2.congr_fderiv (ContinuousLinearMap.ext fun z => by simp [h1])
  have h2 : HasFDerivAt (fun x : Space => ‖x‖ • f (radial x)) ((angularD f θ).comp (project θ) +
      (innerSL ℝ θ.val).smulRight (f θ)) θ.val := by
    refine (hn.smul hg).congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
    simp [h1,hd]
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have h3 : ‖q‖⁻¹ • q = θ.val := by
    rw [hθ,radial,dif_neg hq]
  have h4 : HasFDerivAt (fun x : Space => ‖q‖⁻¹ • x) (‖q‖⁻¹ • ContinuousLinearMap.id ℝ Space) q :=
    (‖q‖⁻¹ • ContinuousLinearMap.id ℝ Space).hasFDerivAt
  have h5 := (HasFDerivAt.comp (g := fun x : Space => ‖x‖ • f (radial x)) q
    (by rw [h3]; exact h2) h4).const_smul ‖q‖
  refine (h5.congr_of_eventuallyEq (.of_forall fun x => ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun z => ?_)
  · change ‖x‖ • f (radial x) = ‖q‖ • ‖‖q‖⁻¹ • x‖ • f (radial (‖q‖⁻¹ • x))
    rw [radial_scale (inv_pos.mpr hq0),norm_smul,norm_inv,norm_norm,smul_smul,
      mul_inv_cancel_left₀ hq0.ne']
  · change ‖q‖ • ((angularD f θ).comp (project θ) +
      (innerSL ℝ θ.val).smulRight (f θ)) (‖q‖⁻¹ • z) = _
    rw [map_smul,smul_inv_smul₀ hq0.ne']

end Cone

section Labels

variable {J : Time.Domain} (D : NormalSlab J Space Space)

/-- The matrix `(g_ij)` of the slice metric in the normal labels. -/
def slabMatrix (p : ℝ × Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => D.slice p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- The difference `h = G - I₃` of the inverse matrix `G = (g^{ij})` and the unit matrix. -/
def inverseDefect (p : ℝ × Space) : Matrix (Fin 3) (Fin 3) ℝ := (slabMatrix D p)⁻¹ - 1

/-- The labels are constant along the time vector, `T(x) = 0`. -/
theorem label_rate (p : ℝ × Space) (i : Fin 3) : D.rate p (fun q => q.2 i) = 0 := by
  have h : derivWithin (fun _ : ℝ => p.2 i) J.carrier p.1 = 0 := by simp
  change (D.n p)⁻¹ * derivWithin (fun _ : ℝ => p.2 i) J.carrier p.1 = 0
  rw [h,mul_zero]

/-- The Euclidean square sum of the components in the Cartesian slots. -/
def cartesianLength {r : ℕ} (F : Space [×r]→L[ℝ] ℝ) : ℝ :=
  frameLength (fun i : Fin 3 => EuclideanSpace.single i 1) F

end Labels

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    {D : NormalSlab J E M}

/-- The observer metric is `1` on T, `0` between T and the slice and `g` on the slice. -/
theorem observer_frame {p : ℝ × M} (hp : p.1 ∈ J.carrier) (v w : E) :
    observer D p (D.T p) (D.T p) = 1 ∧ observer D p (D.T p) (0,v) = 0 ∧
      observer D p (0,v) (0,w) = D.slice p v w := by
  have hn : D.n p ≠ 0 := (D.positive p.1 hp p.2).ne'
  refine ⟨?_,?_,observer_slice D hp v w⟩
  · rw [observer_split D hp]
    simp only [T,map_zero,add_zero]
    field_simp
  · rw [observer_split D hp]
    simp [T]

/-- The matrix of the spacetime metric in the frame `(∂_t, e_i)` has the determinant
`-n² det(g_ij)`, so that the density of the spacetime volume is `n √det(g_ij)`. -/
theorem spacetime_density {κ : Type*} [Fintype κ] [DecidableEq κ] {p : ℝ × M}
    (hp : p.1 ∈ J.carrier) (e : κ → E) :
    let v : Unit ⊕ κ → ℝ × E := Sum.elim (fun _ => (1,0)) fun i => (0,e i)
    let m : Matrix κ κ ℝ := Matrix.of fun i j => D.slice p (e i) (e j)
    (Matrix.of fun a c => D.metric p (v a) (v c)).det = -(D.n p)^2 * m.det ∧
      √|(Matrix.of fun a c => D.metric p (v a) (v c)).det| = D.n p * √|m.det| := by
  intro v m
  have hn := D.positive p.1 hp p.2
  have h1 : (Matrix.of fun a c => D.metric p (v a) (v c)) =
      Matrix.fromBlocks (Matrix.of fun _ _ => -(D.n p)^2) 0 0 m := by
    ext a c
    rcases a with a | a <;> rcases c with c | c <;>
      simp [v,m,metric_slice]
  have h2 : (Matrix.of fun a c => D.metric p (v a) (v c)).det = -(D.n p)^2 * m.det := by
    rw [h1,Matrix.det_fromBlocks_zero₂₁,Matrix.det_unique]
    rfl
  refine ⟨h2,?_⟩
  rw [h2,abs_mul,abs_neg,abs_of_pos (pow_pos hn 2),Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hn.le]

/-- Every time level, in particular each cap, has spacetime volume zero. -/
theorem cap_null [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [BorelSpace E] [IsManifold 𝓘(ℝ,E) ∞ M] (t₀ : ℝ) :
    slabVolume D ({t₀} ×ˢ univ) = 0 := by
  have hm : MeasurableSet ({t₀} ×ˢ univ : Set (ℝ × M)) := (measurableSet_singleton t₀).prod .univ
  rw [← lintegral_indicator_one hm,lintegral_slabVolume D (measurable_one.indicator hm)]
  refine (lintegral_eq_zero_of_ae_eq_zero ?_)
  have h : ∀ᵐ t ∂volume.restrict J.carrier, t ≠ t₀ :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (measure_singleton t₀))
  filter_upwards [h] with t ht
  refine (lintegral_congr fun x => ?_).trans lintegral_zero
  rw [indicator_of_notMem (fun hx => ht hx.1),mul_zero]

section Fields

variable {G A : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A]
    [ChartedSpace G A] {O : Set A} (P : PositivePhase D G O)

/-- The amplitude `c = b⁻¹τ`. -/
def amplitude (p : ℝ × M) (θ : A) : ℝ := (P.b p θ)⁻¹ * tau P p θ

/-- The endomorphism `X ↦ χ(X,·)^♯` of the slice tangent space, for the projected χ. -/
def chiEnd (p : ℝ × M) (θ : A) : E →L[ℝ] E := (D.slice p).inverse.comp
  ((P.jet p θ).chi.bilinearComp (.inr ℝ ℝ E) (.inr ℝ ℝ E))

variable {P} {p : ℝ × M} {θ : A} (hp : p.1 ∈ J.carrier)
include hp

/-- `g(χ^♯X,Y) = χ(X,Y)` for slice vectors. -/
theorem chiEnd_pair (X Y : E) :
    D.slice p (chiEnd P p θ X) Y = (P.jet p θ).chi (0,X) (0,Y) := by
  exact DFunLike.congr_fun ((slice_invertible hp).self_apply_inverse
    ((P.jet p θ).chi.bilinearComp (.inr ℝ ℝ E) (.inr ℝ ℝ E) X)) Y

variable (hθ : θ ∈ O)
include hθ

/-- `b = |∇u|⁻¹`. -/
theorem lapse_eq : P.b p θ = (D.length p (P.gradU p θ))⁻¹ := congrArg (·⁻¹) (P.equation p hp θ hθ)

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A]

/-- The vector L is null, tangent to the faces and satisfies `g(L,T) = -1` and `dt(nL) = 1`. -/
theorem null_generator : diff J (P.phase θ) p (P.L p θ) = 0 ∧
    D.metric p (P.L p θ) (P.L p θ) = 0 ∧ D.metric p (P.L p θ) (D.T p) = -1 ∧
    (D.n p • P.L p θ).1 = 1 := by
  have h := P.laws hp hθ
  refine ⟨du_L P hp hθ,h.LL,h.LT,?_⟩
  change D.n p * ((D.n p)⁻¹ + 0) = 1
  rw [add_zero,mul_inv_cancel₀ (D.positive p.1 hp p.2).ne']

/-- The tangent space of the face is `L^⊥`. -/
theorem face_tangent (X : ℝ × E) :
    diff J (P.phase θ) p X = 0 ↔ D.metric p (P.L p θ) X = 0 := by
  have hb : (P.b p θ)⁻¹ ≠ 0 := by
    rw [PositivePhase.b,inv_inv]
    exact (P.positive p hp θ hθ).ne'
  rw [du_pair P hp hθ]
  simp [hb]

/-- On slice vectors `du = -b⁻¹g(N,·)`, with the kernel `N^⊥`. -/
theorem du_section (Y : E) :
    diff J (P.phase θ) p (0,Y) = -((P.b p θ)⁻¹ * D.slice p (normal P p θ) Y) ∧
      (diff J (P.phase θ) p (0,Y) = 0 ↔ D.slice p (normal P p θ) Y = 0) := by
  have hb : (P.b p θ)⁻¹ ≠ 0 := by
    rw [PositivePhase.b,inv_inv]
    exact (P.positive p hp θ hθ).ne'
  have hL : P.L p θ = ((D.n p)⁻¹,normal P p θ) := Prod.ext (add_zero _) (zero_add _)
  have h : D.metric p (P.L p θ) (0,Y) = D.slice p (normal P p θ) Y := by
    rw [hL,metric_slice]
    simp
  rw [du_pair P hp hθ,h]
  exact ⟨rfl,by simp [hb]⟩

/-- Around each point of the slab, the caps included, the time and the phase are the first two
functions of a smooth chart. It has a smooth inverse, preserves the time, and on the slab the face
`{u = s}` is given by the second function. -/
theorem cap_chart {χ : OpenPartialHomeomorph M E} (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hx : p.2 ∈ χ.source) :
    ∃ (split : (ℝ × E) ≃L[ℝ] (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2))
      (ψ : OpenPartialHomeomorph (ℝ × E) (ℝ × E)), (p.1,χ p.2) ∈ ψ.source ∧
        ψ.source ⊆ univ ×ˢ χ.target ∧ ContDiffOn ℝ ∞ ψ ψ.source ∧
        ContDiffOn ℝ ∞ ψ.symm ψ.target ∧ (∀ z, (split (ψ z)).1.1 = z.1) ∧
        ∀ z ∈ ψ.source, z.1 ∈ J.carrier → (split (ψ z)).1.2 = P.u (z.1,χ.symm z.2,θ) := by
  have hr : Module.finrank ℝ (ℝ × E) = Module.finrank ℝ ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) := by
    simp [D.dimension]
  let split := ContinuousLinearEquiv.ofFinrankEq hr
  obtain ⟨p1,x⟩ := p
  have hθ' : θ ∈ (chartAt G θ).source ∩ O := PositivePhase.preferred_angle hθ
  obtain ⟨U,g,hU,hz,hg,he⟩ := (P.smooth χ hχ (chartAt G θ) (chart_mem_maximalAtlas θ) p1 hp x hx θ
    hθ').open_extension
  let ι : ℝ × E → ℝ × E × G := fun z => (z.1,z.2,chartAt G θ θ)
  have hι : ContDiff ℝ ∞ ι := contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  let V : Set (ℝ × E) := ι ⁻¹' U ∩ (univ ×ˢ χ.target)
  have hV : IsOpen V := (hU.preimage hι.continuous).inter (isOpen_univ.prod χ.open_target)
  have hzV : (p1,χ x) ∈ V := ⟨hz,mem_univ _,χ.map_source hx⟩
  have hgV : ContDiffOn ℝ ∞ (g ∘ ι) V := hg.comp hι.contDiffOn fun z hz => hz.1
  have hu {z : ℝ × E} (hz : z ∈ V) (ht : z.1 ∈ J.carrier) :
      g (ι z) = P.u (z.1,χ.symm z.2,θ) := by
    refine (he ⟨⟨ht,mem_univ _⟩,hz.1⟩).trans ?_
    change P.u (z.1,χ.symm z.2,(chartAt G θ).symm (chartAt G θ θ)) = _
    rw [(chartAt G θ).left_inv (mem_chart_source G θ)]
  let L : ℝ × E →L[ℝ] ℝ := fderiv ℝ (g ∘ ι) (p1,χ x)
  have hL : HasFDerivAt (g ∘ ι) L (p1,χ x) :=
    ((hgV.contDiffAt (hV.mem_nhds hzV)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨v,hv⟩ : ∃ v, L (0,v) ≠ 0 := by
    by_contra! h0
    refine dx_ne_zero P (p := (p1,x)) hp hθ ?_
    have h1 : HasFDerivAt (fun y : E => (p1,y)) (ContinuousLinearMap.inr ℝ ℝ E) (χ x) :=
      (hasFDerivAt_const p1 _).prodMk (hasFDerivAt_id _)
    have h2 := (hL.comp (χ x) h1).hasMFDerivAt.comp x
      ((contMDiffAt_of_mem_maximalAtlas hχ hx).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := h2.congr_of_eventuallyEq (f₁ := fun x' => P.u (p1,x',θ)) (by
      have hc : ContinuousAt (fun x' => (p1,χ x')) x :=
        continuousAt_const.prodMk (χ.continuousAt hx)
      filter_upwards [hc.preimage_mem_nhds (hV.mem_nhds hzV),χ.open_source.mem_nhds hx] with y hy hs
      refine Eq.trans ?_ (hu hy hp).symm
      exact congrArg (fun z => P.u (p1,z,θ)) (χ.left_inv hs).symm)
    refine ContinuousLinearMap.ext fun w => ?_
    refine (DFunLike.congr_fun h3.mfderiv w).trans ?_
    exact h0 _
  have hf : HasFDerivAt (fun z => (z.1,(g ∘ ι) z)) ((ContinuousLinearMap.fst ℝ ℝ E).prod L)
      (p1,χ x) := hasFDerivAt_fst.prodMk hL
  have hs : Function.Surjective (fderiv ℝ (fun z => (z.1,(g ∘ ι) z)) (p1,χ x)) := fun a => by
    rw [hf.fderiv]
    refine ⟨(a.1,((a.2 - L (a.1,0))/L (0,v)) • v),Prod.ext rfl ?_⟩
    have h1 : ((a.1,((a.2 - L (a.1,0))/L (0,v)) • v) : ℝ × E) =
        (a.1,0) + ((a.2 - L (a.1,0))/L (0,v)) • (0,v) := by simp
    change L _ = a.2
    rw [h1,map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]
    ring
  obtain ⟨ψ,h1,h2,h3,h4,h5⟩ := Coarea.local_coordinates split hV hzV
    (contDiff_fst.contDiffOn.prodMk hgV) hs
  exact ⟨split,ψ,h1,fun z hz => (h2 hz).2,h3,h4,fun z => congrArg Prod.fst (h5 z),
    fun z hz ht => (congrArg Prod.snd (h5 z)).trans (hu (h2 hz) ht)⟩

end Fields

section Norm

variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ,E) ∞ M] [MeasurableSpace M]
    [BorelSpace M] [MeasurableSpace E] [BorelSpace E]
    {G A : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A]
    [ChartedSpace G A] [IsManifold 𝓘(ℝ,G) ∞ A] [SecondCountableTopology A] [MeasurableSpace A]
    [BorelSpace A] {O : Set A} (P : PositivePhase D G O)

/-- The squared norm on the part of a face in a Borel set U is the iterated integral over the
sections, for the pointwise length f of a field. -/
theorem face_norm {f : ℝ × M → ℝ≥0∞} (hf : Measurable f) {U : Set (ℝ × M)} (hU : MeasurableSet U)
    (s : ℝ) (θ : A) : eLpNorm f 2 ((face P s θ).restrict U) ^ 2 =
      ∫⁻ t in J.carrier, ∫⁻ x in {x | (t,x) ∈ U}, f (t,x) ^ 2 ∂sectionArea P t s θ := by
  have h1 : eLpNorm f 2 ((face P s θ).restrict U) ^ 2 = ∫⁻ p in U, f p ^ 2 ∂face P s θ := by
    have h2 := eLpNorm_nnreal_pow_eq_lintegral (μ := (face P s θ).restrict U) (f := f)
      (p := 2) two_ne_zero
    simpa using h2
  rw [h1,← lintegral_indicator hU,lintegral_face P ((hf.pow_const 2).indicator hU)]
  refine setLIntegral_congr_fun (carrier_measurable J) fun t _ => ?_
  have hm : MeasurableSet {x | (t,x) ∈ U} := measurable_prodMk_left hU
  rw [← lintegral_indicator hm]
  rfl

end Norm

section Angular

variable (P : PositivePhase D ChartPlane (univ : Set Sphere)) (p : ℝ × M) (θ : Sphere)

/-- The field `U_v = Π(d_ωχ[v])Π`, with the angular derivative of the endomorphism of the projected
χ at a fixed point. -/
def screenU : planeAt θ →L[ℝ] E →L[ℝ] E :=
  ((ContinuousLinearMap.compL ℝ E E E (projN P p θ)).comp
    ((ContinuousLinearMap.compL ℝ E E E).flip (projN P p θ))).comp
      (angularD (fun ν => chiEnd P p ν) θ)

theorem screenU_apply (v : planeAt θ) (X : E) : screenU P p θ v X =
    projN P p θ (angularD (fun ν => chiEnd P p ν) θ v (projN P p θ X)) := rfl

/-- The components `w_{v,i} = g(W_v,E_i)` of `W_v = d_ωN[v]` in a slice frame. -/
def normalComp (e : Fin 3 → E) (i : Fin 3) : planeAt θ →L[ℝ] ℝ :=
  ((D.slice p).flip (e i)).comp (normalD P p θ)

/-- The components `N^i = g(N,E_i)` of the normal in a slice frame. -/
def normalCoord (e : Fin 3 → E) (i : Fin 3) : ℝ := D.slice p (normal P p θ) (e i)

/-- The map `J_ωz = A_ω(z-(z·ω)ω) + (z·ω)N_ω`. -/
def normalJ : Space →L[ℝ] E := (normalD P p θ).comp (project θ) +
  (innerSL ℝ (θ : Space)).smulRight (normal P p θ)

theorem normalJ_apply (z : Space) : normalJ P p θ z =
    normalD P p θ (project θ z) + ⟪(θ : Space),z⟫ • normal P p θ := rfl

variable {P p θ} [IsManifold 𝓘(ℝ,E) ∞ M] (hp : p.1 ∈ J.carrier)
include hp

/-- An expression in the optical jet which is smooth in the charts is smooth in the angle. -/
theorem jet_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : Jet (ℝ × E) → F}
    (hs : (P.optical p θ).Smooth (fun q => φ ((P.optical p θ).jet q))) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ,F) ∞ (fun ν => φ (P.jet p ν)) θ := by
  have hf := PositivePhase.Fibre.of_jet hp hs
  let ψ := chartAt ChartPlane θ
  have hq : (coords (preferred p) p,ψ θ) ∈ (P.optical p θ).R :=
    P.mem_optics (preferred_atlas p) (chart_mem_maximalAtlas θ) hp (preferred_source p)
      (PositivePhase.preferred_angle (mem_univ θ))
  have hd : ContDiffAt ℝ ∞ (fun ξ => φ ((P.optical p θ).jet (coords (preferred p) p,ξ))) (ψ θ) := by
    have hc := (hf.smooth _ hq).comp (ψ θ) (t := (P.optical p θ).R)
      (s := ψ.target ∩ ψ.symm ⁻¹' univ) (contDiffWithinAt_const.prodMk contDiffWithinAt_id)
        fun ξ hξ => ⟨hq.1,hξ⟩
    exact hc.contDiffAt ((P.open_angles ψ).mem_nhds hq.2)
  refine (hd.contMDiffAt.comp θ (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas θ)
    (mem_chart_source _ θ))).congr_of_eventuallyEq ?_
  filter_upwards [ψ.open_source.mem_nhds (mem_chart_source _ θ)] with ν hν
  exact hf.value ν ⟨hν,mem_univ _⟩

theorem chi_smooth : ContMDiffAt (𝓡 2) 𝓘(ℝ,Form (ℝ × E)) ∞ (fun ν => (P.jet p ν).chi) θ :=
  jet_smooth hp (φ := Jet.chi) LocalOptics.smooth_chi

/-- The projected angular derivative of χ on vectors. -/
theorem dchi_apply (v : planeAt θ) (X Y : ℝ × E) : P.dchi p θ (direction θ v) X Y =
    angularD (fun ν => (P.jet p ν).chi) θ v (P.proj p θ X) (P.proj p θ Y) := by
  have h (ν : Sphere) : AngularGeometry.pull (P.proj p ν) (two (P.jet p ν).chi) =
      two (P.jet p ν).chi := by
    have hl := P.laws hp (mem_univ ν)
    refine ContinuousMultilinearMap.ext fun m => ?_
    change (P.jet p ν).chi ((P.jet p ν).proj (m 0)) ((P.jet p ν).proj (m 1)) = _
    rw [hl.chi_proj_left,hl.chi_proj_right]
    rfl
  have h2 : angularD (fun ν => two (P.jet p ν).chi) θ v =
      two (angularD (fun ν => (P.jet p ν).chi) θ v) :=
    angularD_clm (F := Form (ℝ × E)) (G := (ℝ × E) [×2]→L[ℝ] ℝ) (two (V := ℝ × E))
      (chi_smooth hp) v
  have h1 : P.dchi p θ (direction θ v) = untwo (AngularGeometry.pull (P.proj p θ)
      (two (angularD (fun ν => (P.jet p ν).chi) θ v))) := by
    rw [← h2,← angular_direction]
    simp only [PositivePhase.dchi,PositivePhase.dang₂,PositivePhase.dang,h]
  rw [h1]
  rfl

/-- `g(U_vX,Y) = (𝔡_vχ)(X,Y)`, so that U is the projected angular derivative of χ with a raised
slot. -/
theorem screenU_pair (v : planeAt θ) (X Y : E) : D.slice p (screenU P p θ v X) Y =
    P.dchi p θ (direction θ v) (0,X) (0,Y) := by
  have hs (X Y : E) : D.slice p (projN P p θ X) Y = D.slice p X (projN P p θ Y) := by
    have h := (P.laws hp (mem_univ θ)).proj_symm (0,X) (0,Y)
    change D.metric p (P.proj p θ (0,X)) (0,Y) = D.metric p (0,X) (P.proj p θ (0,Y)) at h
    rw [proj_slice,proj_slice,metric_slice D,metric_slice D] at h
    simpa using h
  obtain ⟨C,hC⟩ : ∃ C : Form (ℝ × E) →L[ℝ] E →L[ℝ] E, ∀ F X, C F X =
      (D.slice p).inverse ((F (0,X)).comp (.inr ℝ ℝ E)) :=
    ⟨(ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E (D.slice p).inverse).comp
      ((ContinuousLinearMap.compL ℝ E ((ℝ × E) →L[ℝ] ℝ) (E →L[ℝ] ℝ)
        ((ContinuousLinearMap.inr ℝ ℝ E).precomp ℝ)).comp
          ((ContinuousLinearMap.compL ℝ E (ℝ × E) ((ℝ × E) →L[ℝ] ℝ)).flip (.inr ℝ ℝ E))),
      fun _ _ => rfl⟩
  have he : (fun ν => chiEnd P p ν) = fun ν => C (P.jet p ν).chi :=
    funext fun ν => ContinuousLinearMap.ext fun X => by
      rw [hC]
      exact congrArg (D.slice p).inverse (ContinuousLinearMap.ext fun _ => rfl)
  have h1 : angularD (fun ν => chiEnd P p ν) θ v =
      C (angularD (fun ν => (P.jet p ν).chi) θ v) := by
    rw [he]
    exact angularD_clm C (chi_smooth hp) v
  rw [screenU_apply,hs,h1,dchi_apply hp,proj_slice,proj_slice,hC]
  exact DFunLike.congr_fun ((slice_invertible hp).self_apply_inverse _) _

/-- At a fixed point `J_q̂` is the differential of `q ↦ |q|N(p,q/|q|)` at every `q ≠ 0`. -/
theorem normalJ_deriv {q : Space} (hq : q ≠ 0) :
    HasFDerivAt (fun q : Space => ‖q‖ • normal P p (radial q)) (normalJ P p (radial q)) q :=
  cone_deriv hq (normal_smooth P hp (mem_univ _))

end Angular
end Curvature.Optical.PhaseSlab
