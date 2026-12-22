import Curvature.Dispersive.Phase.Angular
import Curvature.Initial.AngularChain
import Curvature.Optical.PhaseSlab.Incoming

/-!
# Angular derivatives of the normal

The objects of `st:geometry-scope:setting` (N1), (N3). At a point of the slab the normal is a
smooth map from the round sphere to the tangent space of the slice. Its differential A, round
Hessian B, the forms `G = A^*g`, `H = G - σ`, the projection `C = Π_N B` and `R = B + σN` are
defined as linear and bilinear maps on the plane `T_ωS² = ω^⊥`. Hilbert-Schmidt lengths are
square sums over orthonormal bases of this plane and do not depend on the basis.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.PhaseSlab

open Angular (Sphere Space planeAt identifyPlane)
open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)
open ClosedData (coords)
open Dispersive (angularD angularD_apply)
open Initial.Coercivity (radial radial_unit symbol)

section Round

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Sphere → F} {θ : Sphere}

/-- The round Hessian `∇^σ d_ω f` for the constant connection of the target. The second slot is the
argument of the differential. -/
def roundH (f : Sphere → F) (θ : Sphere) : planeAt θ →L[ℝ] planeAt θ →L[ℝ] F :=
  (fderiv ℝ (fderiv ℝ (f ∘ radial)) θ.val -
    (ContinuousLinearMap.compL ℝ Space Space F (fderiv ℝ (f ∘ radial) θ.val)).comp
      (symbol θ.val)).bilinearComp (planeAt θ).subtypeL (planeAt θ).subtypeL

theorem roundH_apply (v e : planeAt θ) : roundH f θ v e = Initial.AngularChain.H f θ v e := rfl

theorem angularD_radial (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,F) ∞ f θ) (v : planeAt θ) :
    angularD f θ v = Initial.AngularChain.d f θ v := by
  obtain ⟨u,rfl⟩ := (identifyPlane θ).surjective v
  rw [angularD_apply,Initial.AngularChain.first_eq hf]

/-- `(∇^σ d f)(u,Y) = u(df(Y)) - df(∇^σ_u Y)` for a tangent field Y. In coordinates this is
`∂_a∂_b f - Γ^c_{ab}(σ)∂_c f`. -/
theorem roundH_intrinsic (hf : ContMDiff (𝓡 2) 𝓘(ℝ,F) ∞ f)
    {Y : TangentField Angular.ChartPlane Sphere}
    (hY : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞ (T% Y) θ) (u : TangentSpace (𝓡 2) θ) :
    roundH f θ (identifyPlane θ u) (identifyPlane θ (Y θ)) =
      (show F from mfderiv (𝓡 2) 𝓘(ℝ,F)
        (fun ν => angularD f ν (identifyPlane ν (Y ν))) θ u) -
      angularD f θ (identifyPlane θ
        (Coarea.Polar.round_riemannian.toSmoothMetric.vectorDerivative Y θ u)) := by
  have he : (fun q => Initial.AngularChain.d f q (identifyPlane q (Y q))) =
      fun ν => angularD f ν (identifyPlane ν (Y ν)) :=
    funext fun ν => (angularD_radial hf.contMDiffAt _).symm
  rw [roundH_apply,Initial.AngularChain.intrinsic hf.contMDiffAt hY,he]
  exact congrArg₂ (· - ·) rfl (angularD_radial hf.contMDiffAt _).symm

/-- The round Hessian is symmetric. -/
theorem roundH_symm (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,F) ∞ f θ) (v e : planeAt θ) :
    roundH f θ v e = roundH f θ e v := by
  have h := ((Initial.AngularChain.extension hf).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).isSymmSndFDerivAt
      (n := 2) (by rw [minSmoothness_of_isRCLikeNormedField])
  change fderiv ℝ (fderiv ℝ (f ∘ radial)) θ.val v.val e.val -
      fderiv ℝ (f ∘ radial) θ.val (⟪v.val,e.val⟫ • θ.val) =
    fderiv ℝ (fderiv ℝ (f ∘ radial)) θ.val e.val v.val -
      fderiv ℝ (f ∘ radial) θ.val (⟪e.val,v.val⟫ • θ.val)
  rw [h v.val e.val,real_inner_comm]

section Quadratic

variable {g : Form F} (hs : ∀ x y, g x y = g y x)
include hs

theorem quad_deriv (x : F) : HasFDerivAt (fun y => g y y) ((2:ℝ) • g x) x := by
  refine (g.hasFDerivAt.clm_apply (hasFDerivAt_id x)).congr_fderiv
    (ContinuousLinearMap.ext fun v => ?_)
  change g x v + g v x = 2 * g x v
  rw [hs v x]
  ring

theorem quad_second (x v e : F) :
    fderiv ℝ (fderiv ℝ fun y => g y y) x v e = 2 * g v e := by
  have h : fderiv ℝ (fun y => g y y) = fun x => ((2:ℝ) • g) x :=
    funext fun x => (quad_deriv hs x).fderiv
  rw [h,((2:ℝ) • g).hasFDerivAt.fderiv]
  rfl

omit hs in
theorem quad_smooth : ContDiff ℝ ∞ fun y => g y y := g.contDiff.clm_apply contDiff_id

/-- First and second angular derivatives of `g(f,f)`. -/
theorem angular_quad (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,F) ∞ f θ) (v e : planeAt θ) :
    angularD (fun ν => g (f ν) (f ν)) θ v = 2 * g (f θ) (angularD f θ v) ∧
    roundH (fun ν => g (f ν) (f ν)) θ v e =
      2 * g (angularD f θ v) (angularD f θ e) + 2 * g (f θ) (roundH f θ v e) := by
  have hq : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun ν => g (f ν) (f ν)) θ :=
    quad_smooth.contMDiff.contMDiffAt.comp θ hf
  have hc := (quad_smooth (g := g)).contDiffAt (x := f θ)
  rw [angularD_radial hq,roundH_apply,angularD_radial hf,angularD_radial hf]
  have h1 := Initial.AngularChain.first_at hc hf v
  have h2 := Initial.AngularChain.second_at hc hf v e
  rw [(quad_deriv hs _).fderiv] at h1 h2
  rw [quad_second hs] at h2
  exact ⟨h1,h2⟩

end Quadratic

/-! ### Hilbert-Schmidt lengths -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A fixed orthonormal basis of the plane, used in the definition of the lengths. -/
def planeBasis (θ : Sphere) : OrthonormalBasis (Fin 2) ℝ (planeAt θ) :=
  (stdOrthonormalBasis ℝ (planeAt θ)).reindex (finCongr (Angular.planeAt_finrank θ))

/-- The trace of a bilinear map on the plane does not depend on the orthonormal basis. -/
theorem plane_trace (Q : planeAt θ →L[ℝ] planeAt θ →L[ℝ] V)
    (b c : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) : ∑ a, Q (b a) (b a) = ∑ a, Q (c a) (c a) := by
  have hb (a) : b a = ∑ i, ⟪c i,b a⟫ • c i := (c.sum_repr' (b a)).symm
  calc ∑ a, Q (b a) (b a) = ∑ a, ∑ i, ∑ j, (⟪c i,b a⟫ * ⟪c j,b a⟫) • Q (c i) (c j) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        conv_lhs => rw [hb a]
        simp only [map_sum,map_smul,sum_apply,smul_apply,Finset.smul_sum,smul_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
    _ = ∑ i, ∑ j, (∑ a, ⟪c i,b a⟫ * ⟪c j,b a⟫) • Q (c i) (c j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.sum_smul ..).symm
    _ = ∑ a, Q (c a) (c a) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h (j) : ∑ a, ⟪c i,b a⟫ * ⟪c j,b a⟫ = if i = j then 1 else 0 := by
          rw [← orthonormal_iff_ite.mp c.orthonormal i j,← b.sum_inner_mul_inner (c i) (c j)]
          exact Finset.sum_congr rfl fun a _ => by rw [real_inner_comm (c j)]
        simp only [h,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

/-- The length `(Σ|A_a|²)^{1/2}` of a linear map on the plane. -/
def length₁ (g : Form V) (A : planeAt θ →L[ℝ] V) : ℝ :=
  √(∑ a, g (A (planeBasis θ a)) (A (planeBasis θ a)))

/-- The length `(Σ|B_ab|²)^{1/2}` of a bilinear map on the plane. -/
def length₂ (g : Form V) (B : planeAt θ →L[ℝ] planeAt θ →L[ℝ] V) : ℝ :=
  √(∑ a, ∑ c, g (B (planeBasis θ a) (planeBasis θ c)) (B (planeBasis θ a) (planeBasis θ c)))

theorem length₁_basis (g : Form V) (A : planeAt θ →L[ℝ] V)
    (b : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) :
    length₁ g A = √(∑ a, g (A (b a)) (A (b a))) :=
  congrArg Real.sqrt (plane_trace (g.bilinearComp A A) (planeBasis θ) b)

theorem length₂_basis (g : Form V) (B : planeAt θ →L[ℝ] planeAt θ →L[ℝ] V)
    (b : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) :
    length₂ g B = √(∑ a, ∑ c, g (B (b a) (b c)) (B (b a) (b c))) := by
  refine congrArg Real.sqrt ?_
  have h1 (a) : ∑ c, g (B (planeBasis θ a) (planeBasis θ c)) (B (planeBasis θ a) (planeBasis θ c)) =
      ∑ c, g (B (planeBasis θ a) (b c)) (B (planeBasis θ a) (b c)) :=
    plane_trace (g.bilinearComp (B (planeBasis θ a)) (B (planeBasis θ a))) (planeBasis θ) b
  simp only [h1]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun a c => g (B (b a) (b c)) (B (b a) (b c)))]
  exact Finset.sum_congr rfl fun c _ => plane_trace
    (g.bilinearComp (B.flip (b c)) (B.flip (b c))) (planeBasis θ) b

end Round

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    {D : NormalSlab J E M}

section Projection

variable {G A : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A]
    [ChartedSpace G A] {O : Set A} (P : PositivePhase D G O) {p : ℝ × M} {θ : A}

/-- The orthogonal projection `Π_N` of slice vectors to `N^⊥`. -/
def projN (p : ℝ × M) (θ : A) : E →L[ℝ] E :=
  .id ℝ E - ((D.slice p).flip (normal P p θ)).smulRight (normal P p θ)

theorem projN_apply (v : E) :
    projN P p θ v = v - D.slice p v (normal P p θ) • normal P p θ := rfl

/-- `Π_N` is the screen projection on slice vectors. -/
theorem proj_slice (v : E) :
    P.proj p θ ((0:ℝ),v) = ((0:ℝ),projN P p θ v) := by
  have hT : D.metric p ((0:ℝ),v) (D.T p) = 0 := by
    rw [metric_slice D]
    change -(D.n p)^2 * 0 * (D.n p)⁻¹ + D.slice p v 0 = 0
    rw [map_zero]
    ring
  have hN : D.metric p ((0:ℝ),v) (P.N p θ) = D.slice p v (normal P p θ) := by
    rw [metric_slice D,mul_zero,zero_mul,zero_add,N_eq]
  change ((0:ℝ),v) + D.metric p ((0:ℝ),v) (D.T p) • D.T p -
    D.metric p ((0:ℝ),v) (P.N p θ) • P.N p θ = _
  rw [hT,hN,zero_smul,add_zero,N_eq]
  refine Prod.ext ?_ rfl
  change (0:ℝ) - D.slice p v (normal P p θ) * 0 = 0
  ring

/-- The derivative `∇^P_X Y = Π_N ∇^E_X Y` of a slice field, used for screen fields Y. -/
def covP (θ : A) (p : ℝ × M) (Y : ℝ × M → E) : ℝ × E →L[ℝ] E := (projN P p θ).comp (covE D p Y)

/-- `Z = ζ - ε` is the section differential of `log b`. -/
theorem zeta_sub (X : ℝ × E) : (P.jet p θ).zeta X - (P.jet p θ).kappa X =
    diff J (P.logb θ) p (P.proj p θ X) := by
  rw [Jet.zeta_apply,add_sub_cancel_left]
  rfl

theorem projN_normal (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (v : E) :
    D.slice p (projN P p θ v) (normal P p θ) = 0 := by
  rw [projN_apply,map_sub,map_smul,sub_apply,smul_apply,normal_unit P hp hθ,smul_eq_mul,mul_one,
    sub_self]

theorem projN_eq {v : E} (hv : D.slice p v (normal P p θ) = 0) : projN P p θ v = v := by
  rw [projN_apply,hv,zero_smul,sub_zero]

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A]

/-- A field which is smooth in the charts is smooth in the angle at a fixed point. -/
private theorem fibre_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : A → F}
    {f' : (ℝ × E) × G → F} (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
    (hf' : (P.optics (preferred_atlas p) (chart_mem_maximalAtlas θ)).Smooth f')
    (h : ∀ ν ∈ (chartAt G θ).source ∩ O, f ν = f' (coords (preferred p) p,chartAt G θ ν)) :
    ContMDiffAt 𝓘(ℝ,G) 𝓘(ℝ,F) ∞ f θ := by
  let ψ := chartAt G θ
  have hq : (coords (preferred p) p,ψ θ) ∈
      (P.optics (preferred_atlas (E := E) p) (chart_mem_maximalAtlas θ)).R :=
    P.mem_optics (preferred_atlas p) (chart_mem_maximalAtlas θ) hp (preferred_source p)
      (PositivePhase.preferred_angle hθ)
  have hd : ContDiffAt ℝ ∞ (fun ξ => f' (coords (preferred p) p,ξ)) (ψ θ) := by
    have hc := (hf' _ hq).comp (ψ θ) (t := (P.optics (preferred_atlas (E := E) p)
      (chart_mem_maximalAtlas θ)).R) (s := ψ.target ∩ ψ.symm ⁻¹' O)
        (contDiffWithinAt_const.prodMk contDiffWithinAt_id) fun ξ hξ => ⟨hq.1,hξ⟩
    exact hc.contDiffAt ((P.open_angles ψ).mem_nhds hq.2)
  refine (hd.contMDiffAt.comp θ (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas θ)
    (mem_chart_source G θ))).congr_of_eventuallyEq ?_
  filter_upwards [(ψ.open_source.inter P.isOpen).mem_nhds (PositivePhase.preferred_angle hθ)]
    with ν hν
  exact h ν hν

/-- At a fixed point the normal is smooth in the angle. -/
theorem normal_smooth (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    ContMDiffAt 𝓘(ℝ,G) 𝓘(ℝ,E) ∞ (fun ν => normal P p ν) θ := by
  have h : ContMDiffAt 𝓘(ℝ,G) 𝓘(ℝ,ℝ × E) ∞ (fun ν => P.N p ν) θ :=
    fibre_smooth P hp hθ (LocalOptics.smooth_N (P := P.optics _ _)) fun ν hν => by
      rw [P.N_chart (preferred_atlas p) (chart_mem_maximalAtlas θ) hp (preferred_source p) hν,
        frame_preferred]
  exact (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := E)).contMDiff.contMDiffAt.comp θ h

theorem lapse_smooth (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    ContMDiffAt 𝓘(ℝ,G) 𝓘(ℝ,ℝ) ∞ (fun ν => P.b p ν) θ :=
  fibre_smooth P hp hθ (LocalOptics.smooth_b (P := P.optics _ _)) fun _ hν =>
    (P.b_chart (preferred_atlas p) (chart_mem_maximalAtlas θ) hp (preferred_source p) hν).symm

theorem phase_smooth (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    ContMDiffAt 𝓘(ℝ,G) 𝓘(ℝ,ℝ) ∞ (fun ν => P.phase ν p) θ :=
  fibre_smooth P hp hθ (P.smooth_uIn (preferred_atlas p) (chart_mem_maximalAtlas θ))
    fun ν hν => by
      change P.u (p.1,p.2,ν) = P.u (p.1,(preferred p).symm (preferred p p.2),_)
      rw [(preferred p).left_inv (preferred_source p),(chartAt G θ).left_inv hν.1]

end Projection

section Objects

variable (P : PositivePhase D (EuclideanSpace ℝ (Fin 2)) (univ : Set Sphere)) (p : ℝ × M)
    (θ : Sphere)

/-- `A = d_ω N`, a linear map from `T_ωS²` to the slice tangent space. -/
def normalD : planeAt θ →L[ℝ] E := angularD (fun ν => normal P p ν) θ

/-- `B = ∇^σ d_ω N`. -/
def normalH : planeAt θ →L[ℝ] planeAt θ →L[ℝ] E := roundH (fun ν => normal P p ν) θ

/-- `G_ab = g(A_a,A_b)`. -/
def normalG : planeAt θ →L[ℝ] planeAt θ →L[ℝ] ℝ :=
  (D.slice p).bilinearComp (normalD P p θ) (normalD P p θ)

/-- The round metric on the plane `T_ωS²`. -/
def round (θ : Sphere) : planeAt θ →L[ℝ] planeAt θ →L[ℝ] ℝ := innerSL ℝ

/-- `C_ab = Π_N B_ab`. -/
def normalC : planeAt θ →L[ℝ] planeAt θ →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ (planeAt θ) E E (projN P p θ)).comp (normalH P p θ)

/-- `H = G - σ`. -/
def normalE : planeAt θ →L[ℝ] planeAt θ →L[ℝ] ℝ := normalG P p θ - round θ

/-- `R_ab = B_ab + σ_ab N`. -/
def normalR : planeAt θ →L[ℝ] planeAt θ →L[ℝ] E := normalH P p θ +
  (ContinuousLinearMap.compL ℝ (planeAt θ) ℝ E
    (ContinuousLinearMap.toSpanSingleton ℝ (normal P p θ))).comp (round θ)

variable {p θ}

theorem normalG_apply (v w : planeAt θ) :
    normalG P p θ v w = D.slice p (normalD P p θ v) (normalD P p θ w) := rfl

theorem normalC_apply (v w : planeAt θ) :
    normalC P p θ v w = projN P p θ (normalH P p θ v w) := rfl

theorem normalE_apply (v w : planeAt θ) : normalE P p θ v w = normalG P p θ v w - ⟪v,w⟫ := rfl

theorem normalR_apply (v w : planeAt θ) :
    normalR P p θ v w = normalH P p θ v w + ⟪v,w⟫ • normal P p θ := rfl

/-- `|A|² = tr_σ G`. -/
theorem normalD_length (b : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) :
    length₁ (D.slice p) (normalD P p θ) = √(∑ a, normalG P p θ (b a) (b a)) :=
  length₁_basis _ _ b

/-- `|σ| = √2`. -/
theorem round_length : length₂ (ContinuousLinearMap.mul ℝ ℝ) (round θ) = √2 := by
  refine congrArg Real.sqrt ?_
  have h (a c) : round θ (planeBasis θ a) (planeBasis θ c) = if a = c then 1 else 0 :=
    orthonormal_iff_ite.mp (planeBasis θ).orthonormal a c
  simp [h]

end Objects

end Curvature.Optical.PhaseSlab
