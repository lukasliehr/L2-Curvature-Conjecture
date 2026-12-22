import Curvature.Optical.AngularGeometry.SlabAmbient
import Curvature.Optical.Negative
import Curvature.Optical.PhaseSlab.Incoming

/-!
# The signed optical data of an increasing phase

For `st:fd093-1:face` and `st:fd093-1:face-chart`. On the open time interior the phase `U = -u` is
normal optical data in the convention `TU < 0` of `st:fm098-1:normal-optical-data`. Its null lapse
is b and its normal is N, so its frame, projector and screen fields are those of the slab. The
fields of the slab are smooth up to the included endpoints and extend the identities there.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.PhaseSlab

open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)
open Tensor (oneFormEquiv)
open scoped NormalFoliation

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {θ : A}

local notation "𝓐" => 𝓘(ℝ,ℝ × E)

/-- The mean curvature of the open product vanishes on a maximal slab. -/
theorem ambient_maximal (hm : D.Maximal) (q : times J × M) : D.ambient.H q = 0 := by
  have hp : (slabPoint q).1 ∈ J.carrier := interior_subset (slabPoint_interior q)
  let Q : Lin E E := (D.slice (slabPoint q)).inverse.comp (D.k (slabPoint q))
  have hs : ∀ v : TangentSpace 𝓘(ℝ,E) q.2,
      (show E from (D.ambient.embedded q.1).shape q.2 v) = Q v := fun v => by
    have hi : (D.slice (slabPoint q)).IsInvertible := slice_invertible hp
    refine hi.injective (ContinuousLinearMap.ext fun w => ?_)
    have he := (D.ambient.embedded q.1).shape_lower q.2 v w
    rw [D.ambient.leaf_metric,← D.ambient.second_eq] at he
    exact (he.trans (D.ambient_second q.1 q.2 v w)).trans
      (DFunLike.congr_fun (hi.self_apply_inverse _) w).symm
  have ht : (D.ambient.embedded q.1).mean q.2 = Chart.traceL Q :=
    (congrArg (LinearMap.trace ℝ E) (LinearMap.ext hs)).trans (Chart.traceL_apply Q).symm
  exact ht.trans (hm (slabPoint q) hp)

section Datum

variable (hθ : θ ∈ O)
include hθ

theorem open_du (q : times J × M) (X : ℝ × E) :
    mvfderiv 𝓐 (fun q : times J × M => P.phase θ (slabPoint q)) q X =
      diff J (P.phase θ) (slabPoint q) X :=
  open_diff (smooth_phase P hθ) q X

theorem open_gradient (q : times J × M) :
    gradient 𝓐 D.ambient.metric (fun q : times J × M => P.phase θ (slabPoint q)) q =
      -((P.b (slabPoint q) θ)⁻¹ • P.L (slabPoint q) θ) := by
  have hp : (slabPoint q).1 ∈ J.carrier := interior_subset (slabPoint_interior q)
  have hl := P.laws hp hθ
  refine hl.invertible.injective (ContinuousLinearMap.ext fun X => ?_)
  have h1 := D.ambient.smooth.gradient_pairing
    (fun q : times J × M => P.phase θ (slabPoint q)) q X
  rw [D.ambient_metric q] at h1
  refine h1.trans ((open_du P hθ q X).trans ((du_pair P hp hθ X).trans ?_))
  change _ = D.metric (slabPoint q) (-((P.b (slabPoint q) θ)⁻¹ • P.L (slabPoint q) θ)) X
  rw [map_neg,map_smul,neg_apply,smul_apply,smul_eq_mul]

end Datum

/-- The signed optical data `U = -u` on the open time interior. -/
def signed (hθ : θ ∈ O) (hv : D.Vacuum) (hm : D.Maximal) :
    Negative D.ambient (univ : Set (times J × M)) where
  dimension := D.dimension
  vacuum := hv
  maximal := ambient_maximal hm
  isOpen := isOpen_univ
  U := -fun q => P.phase θ (slabPoint q)
  smooth := (open_smooth (smooth_phase P hθ)).neg.contMDiffOn
  null := fun q _ => by
    have hp : (slabPoint q).1 ∈ J.carrier := interior_subset (slabPoint_interior q)
    have hl := P.laws hp hθ
    have hL : D.metric (slabPoint q) (P.L (slabPoint q) θ) (P.L (slabPoint q) θ) = 0 := by
      change D.metric _ (D.T _ + P.N _ θ) (D.T _ + P.N _ θ) = 0
      have h1 : D.metric (slabPoint q) (D.T (slabPoint q)) (D.T (slabPoint q)) = -1 := hl.TT
      have h2 : D.metric (slabPoint q) (P.N (slabPoint q) θ) (P.N (slabPoint q) θ) = 1 := hl.NN
      have h3 : D.metric (slabPoint q) (D.T (slabPoint q)) (P.N (slabPoint q) θ) = 0 := hl.TN
      have h4 : D.metric (slabPoint q) (P.N (slabPoint q) θ) (D.T (slabPoint q)) = 0 := hl.NT
      simp only [map_add,add_apply,h1,h2,h3,h4]
      norm_num
    have hg : gradient 𝓐 D.ambient.metric (-fun q : times J × M => P.phase θ (slabPoint q)) q =
        (P.b (slabPoint q) θ)⁻¹ • P.L (slabPoint q) θ := by
      have h := open_gradient P hθ q
      rw [gradient] at h ⊢
      rw [mvfderiv_neg,map_neg,h]
      exact neg_neg ((P.b (slabPoint q) θ)⁻¹ • P.L (slabPoint q) θ)
    rw [hg]
    refine (D.ambient_metric q _ _).trans ?_
    rw [map_smul,map_smul,smul_apply,hL,smul_zero,smul_zero]
  negative := fun q _ => by
    have hp : (slabPoint q).1 ∈ J.carrier := interior_subset (slabPoint_interior q)
    rw [act,mvfderiv_neg,neg_apply,D.ambient_T,open_du P hθ q,diff_T (smooth_phase P hθ) hp]
    exact neg_neg_of_pos (P.positive (slabPoint q) hp θ hθ)

/-- The incoming null vector is smooth up to the included endpoints. -/
theorem smooth_Lb (hθ : θ ∈ O) : SmoothVector J fun q => P.B q θ := by
  have h : (fun q => P.B q θ) = fun q => (2:ℝ) • D.T q + (-1:ℝ) • P.L q θ := funext fun q => by
    change D.T q - P.N q θ = (2:ℝ) • D.T q + (-1:ℝ) • (D.T q + P.N q θ)
    module
  intro χ hχ
  refine (((D.smooth_T χ hχ).const_smul (2:ℝ)).add
    ((P.smooth_L hθ χ hχ).const_smul (-1:ℝ))).congr fun z _ => ?_
  rw [h]
  simp only [rep,map_add,map_smul]

section Fields

variable (hθ : θ ∈ O) (hv : D.Vacuum) (hm : D.Maximal) (q : times J × M)

/-- The null lapse of the signed data is b. -/
theorem signed_b : (signed P hθ hv hm).b q = P.b (slabPoint q) θ := by
  have hp : (slabPoint q).1 ∈ J.carrier := interior_subset (slabPoint_interior q)
  rw [(signed P hθ hv hm).b_eq]
  have h : act D.ambient.T (signed P hθ hv hm).U q = -D.rate (slabPoint q) (P.phase θ) := by
    change mvfderiv 𝓐 (-fun q : times J × M => P.phase θ (slabPoint q)) q (D.ambient.T q) = _
    rw [mvfderiv_neg,neg_apply,D.ambient_T,open_du P hθ q,diff_T (smooth_phase P hθ) hp]
  rw [h,inv_neg,neg_neg]
  rfl

/-- The unit normal V of the signed data is N. -/
theorem signed_V : (signed P hθ hv hm).V q = P.N (slabPoint q) θ := by
  have hp : (slabPoint q).1 ∈ J.carrier := interior_subset (slabPoint_interior q)
  have hb := (P.b_pos hp hθ).ne'
  have h1 : (signed P hθ hv hm).phase.u = fun q : times J × M => P.phase θ (slabPoint q) :=
    neg_neg _
  have h2 : act D.ambient.T (signed P hθ hv hm).phase.u q = (P.b (slabPoint q) θ)⁻¹ := by
    rw [h1,act,D.ambient_T,open_du P hθ q,diff_T (smooth_phase P hθ) hp]
    exact (inv_inv _).symm
  change (-(signed P hθ hv hm).b q) • (gradient 𝓐 D.ambient.metric (signed P hθ hv hm).phase.u q +
    act D.ambient.T (signed P hθ hv hm).phase.u q • D.ambient.T q) = _
  rw [h2,h1,open_gradient P hθ q,signed_b,D.ambient_T]
  change (-P.b (slabPoint q) θ) • (-((P.b (slabPoint q) θ)⁻¹ • (D.T _ + P.N _ θ)) +
    (P.b (slabPoint q) θ)⁻¹ • D.T (slabPoint q)) = _
  rw [smul_add (P.b (slabPoint q) θ)⁻¹,neg_add,add_comm,← add_assoc,add_neg_cancel,zero_add,
    smul_neg,neg_smul,neg_neg,smul_smul,mul_inv_cancel₀ hb,one_smul]

theorem signed_L : (signed P hθ hv hm).L q = P.L (slabPoint q) θ :=
  congrArg₂ (fun X Y : ℝ × E => X + Y) (D.ambient_T q) (signed_V P hθ hv hm q)

theorem signed_B : (signed P hθ hv hm).B q = P.B (slabPoint q) θ :=
  congrArg₂ (fun X Y : ℝ × E => X - Y) (D.ambient_T q) (signed_V P hθ hv hm q)

/-- The projector of the signed data is the screen projection of the slab. -/
theorem signed_proj (X : ℝ × E) :
    ((signed P hθ hv hm).screen.fibre q).proj X = P.proj (slabPoint q) θ X := by
  have hp : (slabPoint q).1 ∈ J.carrier := interior_subset (slabPoint_interior q)
  have hs := (P.laws hp hθ).symm
  have hT : D.ambient.metric q (D.ambient.T q) X = D.metric (slabPoint q) X (D.T (slabPoint q)) :=
    (D.ambient_metric q _ X).trans (by rw [D.ambient_T]; exact hs _ _)
  have hN : D.ambient.metric q ((signed P hθ hv hm).V q) X =
      D.metric (slabPoint q) X (P.N (slabPoint q) θ) :=
    (D.ambient_metric q _ X).trans (by rw [signed_V]; exact hs _ _)
  exact congrArg₂ (fun Y Z : ℝ × E => X + Y - Z)
    (congrArg₂ (fun (c : ℝ) (Y : ℝ × E) => c • Y) hT (D.ambient_T q))
    (congrArg₂ (fun (c : ℝ) (Y : ℝ × E) => c • Y) hN (signed_V P hθ hv hm q))

variable (X Y : ℝ × E)

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
/-- The connection of the open product in a direction equal to one of the slab. -/
private theorem open_cov {Z : TangentField (ℝ × E) (times J × M)} {Z' : ℝ × M → ℝ × E}
    (hZ : SmoothVector J Z') (h : ∀ q, Z q = Z' (slabPoint q)) {W : TangentSpace 𝓐 q} {W' : ℝ × E}
    (hW : W = W') : D.ambient.smooth.vectorDerivative Z q W = D.cov (slabPoint q) Z' W' := by
  rw [show Z = openField Z' from funext h,hW]
  exact open_derivative D hZ q W'

/-- `χ` of the signed data is `χ` of the slab. -/
theorem signed_chi : letI := tangent_finite 𝓐 q
    bilinear ((signed P hθ hv hm).chi q) X Y =
    (P.jet (slabPoint q) θ).chi X Y := by
  letI := tangent_finite 𝓐 q
  refine ((signed P hθ hv hm).phase.chi_apply q X Y).trans ((D.ambient_metric q _ _).trans ?_)
  rw [open_cov q (P.smooth_L hθ) (signed_L P hθ hv hm) (signed_proj P hθ hv hm q X)]
  exact congrArg (D.metric (slabPoint q) _) (signed_proj P hθ hv hm q Y)

/-- `χ̲` of the signed data is `χ̲` of the slab. -/
theorem signed_chiB : letI := tangent_finite 𝓐 q
    bilinear ((signed P hθ hv hm).chiBar q) X Y =
    chiB P (slabPoint q) θ X Y := by
  letI := tangent_finite 𝓐 q
  refine ((signed P hθ hv hm).chiBar_apply q X Y).trans ((D.ambient_metric q _ _).trans ?_)
  rw [open_cov q (smooth_Lb P hθ) (signed_B P hθ hv hm) (signed_proj P hθ hv hm q X)]
  exact congrArg (D.metric (slabPoint q) _) (signed_proj P hθ hv hm q Y)

/-- `κ = k(V,·)` on the screen. -/
theorem signed_kappa : oneFormEquiv _ ((signed P hθ hv hm).kappa q) X =
    (P.jet (slabPoint q) θ).kappa X := by
  rw [Negative.kappa,Pi.neg_apply,map_neg,LinearMap.neg_apply,ScreenField.lower_apply]
  refine congrArg Neg.neg ((D.ambient_metric q _ _).trans ?_)
  rw [SmoothMetric.cov,open_cov q D.smooth_T D.ambient_T (signed_V P hθ hv hm q)]
  exact congrArg (D.metric (slabPoint q) _) (signed_proj P hθ hv hm q X)

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
theorem open_logn : mvfderiv 𝓐 (Real.log ∘ D.ambient.lapseValue) q X =
    (P.jet (slabPoint q) θ).dn X := open_diff P.smooth_logn q X

theorem open_logb : mvfderiv 𝓐 (Real.log ∘ (signed P hθ hv hm).b) q X =
    (P.jet (slabPoint q) θ).db X := by
  have h : Real.log ∘ (signed P hθ hv hm).b = fun q => P.logb θ (slabPoint q) :=
    funext fun q => congrArg Real.log (signed_b P hθ hv hm q)
  rw [h]
  exact open_diff (P.smooth_logb hθ) q X

/-- `v = d_P log n`. -/
theorem signed_v : oneFormEquiv _ ((signed P hθ hv hm).v q) X = (P.jet (slabPoint q) θ).v X := by
  rw [Negative.v,ScreenField.dP_apply,open_logn P,signed_proj]
  rfl

theorem signed_kappaBar : oneFormEquiv _ ((signed P hθ hv hm).kappaBar q) X =
    (P.jet (slabPoint q) θ).U X := by
  rw [Negative.kappaBar,Pi.sub_apply,map_sub,LinearMap.sub_apply,signed_kappa,signed_v]
  rfl

/-- `ζ = κ + d_P log b`. -/
theorem signed_zeta : oneFormEquiv _ ((signed P hθ hv hm).zeta q) X =
    (P.jet (slabPoint q) θ).zeta X := by
  rw [Negative.zeta,Pi.add_apply,map_add,LinearMap.add_apply,signed_kappa,ScreenField.dP_apply,
    open_logb,signed_proj]
  rfl

/-- `ζ̲` of the signed data is `ζ̲` of `st:error-main:setting` (3). -/
theorem signed_zetaB : oneFormEquiv _ ((signed P hθ hv hm).zetaBar q) X =
    zetaB P (slabPoint q) θ X := by
  rw [Negative.zetaBar,Pi.neg_apply,map_neg,LinearMap.neg_apply,signed_kappaBar,
    zetaB_eq P (interior_subset (slabPoint_interior q)) hθ]

/-- `ξ` of the signed data is `ξ̲` of `st:error-main:setting` (3). -/
theorem signed_xi : oneFormEquiv _ ((signed P hθ hv hm).xi q) X = xiB P (slabPoint q) θ X := by
  rw [Negative.xi,Pi.sub_apply,Pi.add_apply,map_sub,map_add,LinearMap.sub_apply,
    LinearMap.add_apply,signed_kappa,signed_v,signed_zeta,
    xiB_eq P (interior_subset (slabPoint_interior q)) hθ]

theorem signed_delta : (signed P hθ hv hm).delta q = (P.jet (slabPoint q) θ).delta := by
  rw [Negative.delta_eq,signed_V]
  exact D.ambient_second q.1 q.2 _ _

theorem signed_q : (signed P hθ hv hm).q q = (P.jet (slabPoint q) θ).qn := by
  rw [Negative.q,act,open_logn P,signed_V]
  rfl

theorem signed_d : (signed P hθ hv hm).d q = (P.jet (slabPoint q) θ).d := by
  rw [Negative.d_eq,signed_delta,signed_q]
  rfl

theorem signed_nu : (signed P hθ hv hm).nu q = (P.jet (slabPoint q) θ).nu := by
  rw [Negative.nu,Pi.add_apply,signed_delta,signed_q]
  rfl

end Fields

end Curvature.Optical.PhaseSlab
