import Curvature.Dispersive.Phase.Gram
import Curvature.Optical.NormalData.Comparison
import Curvature.Optical.NormalizedPhase.SliceTransport

/-!
# Metric estimates for the global slice chart

Lemma `st:fd119-1:slice-metric`. In round orthonormal coordinates the rows of `A = dΦ_t` are
dual to `∇U = b⁻¹V` and `∇f_v = -b⁻²(d_ωb[v])V + b⁻¹W_v`, so `AA*` is the Gram matrix
estimated in `st:dispersive:chart`. The bound `‖AA*-1‖ ≤ 110h` gives the bounds for A, for its
inverse and for the transported metric. The metric of `E_ω` is `roundLabel`.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.NormalizedPhase

open Angular (Sphere Space ChartPlane planeAt)
open AngularGeometry
open Dispersive (angularD)
open Dispersive.GramMatrix (rows gram near_one forward backward defect)
open NormalData (Event Family Ψ inverse_differential)

variable {τ m : ℝ} {I : Set ℝ} {P : Product τ m I} {U : Family}

/-- The Euclidean metric `e_ω` of the labels `ℝ × T*_ωS²`. -/
def roundLabel {θ : Sphere} (Y Z : PhaseSpace θ) : ℝ :=
  Y.fst * Z.fst + ⟪(InnerProductSpace.toDual ℝ (planeAt θ)).symm Y.snd,
    (InnerProductSpace.toDual ℝ (planeAt θ)).symm Z.snd⟫

theorem roundLabel_eq {θ : Sphere} (e : AngularBasis θ) (Y Z : PhaseSpace θ) :
    roundLabel Y Z = ⟪labelIso e Y,labelIso e Z⟫ := by
  have h (α : planeAt θ →L[ℝ] ℝ) (v : planeAt θ) :
      ⟪(InnerProductSpace.toDual ℝ (planeAt θ)).symm α,v⟫ = α v :=
    InnerProductSpace.toDual_symm_apply
  have h' (α : planeAt θ →L[ℝ] ℝ) (v : planeAt θ) :
      ⟪v,(InnerProductSpace.toDual ℝ (planeAt θ)).symm α⟫ = α v :=
    (real_inner_comm _ _).trans (h α v)
  rw [roundLabel,← e.sum_inner_mul_inner,labelIso_apply,labelIso_apply,PiLp.inner_apply]
  simp only [Fin.sum_univ_two,Fin.sum_univ_three,h,h']
  simp [mul_comm,add_assoc]

theorem roundLabel_self {θ : Sphere} (Y : PhaseSpace θ) : roundLabel Y Y = ‖Y‖^2 := by
  obtain ⟨-,e,-,-⟩ := exists_smoothFrame θ
  rw [roundLabel_eq (e θ),real_inner_self_eq_norm_sq,LinearIsometryEquiv.norm_map]

section Rows

variable (h : Phase P U) {p : Event} (hp : p ∈ P.slab) (θ : Sphere)
include h hp

/-- The spatial differential of `f_v`, with `∇f_v = -b⁻²(d_ωb[v])V + b⁻¹W_v`. -/
theorem Phase.label_slope (v : planeAt θ) (X : Space) :
    fderivWithin ℝ (fun q => P.f U q θ v) P.slab p (0,X) =
      P.h p (-((P.b U p θ)⁻¹^2 * angularD (fun ν => P.b U p ν) θ v) • P.V U p θ +
        (P.b U p θ)⁻¹ • P.W U p θ v) X := by
  let ϑ := Dispersive.velocity θ v
  have hq := mem_center hp θ
  have hb0 : ∀ q ∈ (P.patch θ).R, P.b U q.1 (angle θ q.2) ≠ 0 := fun q hq =>
    (h.b_pos ((P.mem_patch θ).mp hq).1 _).ne'
  have hc : (P.patch θ).Smooth fun q => (P.b U q.1 (angle θ q.2))⁻¹ := (h.smooth_b θ).inv hb0
  have hh : (P.patch θ).Smooth fun q => P.h q.1 := .lift (P.smooth_h.mono inter_subset_left)
  have hw : (P.patch θ).Smooth fun q => P.h q.1 (P.V U q.1 (angle θ q.2)) X :=
    hh.apply₂ (h.smooth_V θ) (.const X)
  have h0 : EqOn (fun q => (h.optics θ).D (h.optics θ).u q ((0:ℝ),X))
      (fun q => -((P.b U q.1 (angle θ q.2))⁻¹ * P.h q.1 (P.V U q.1 (angle θ q.2)) X))
      (P.patch θ).R := fun q hq => by
    dsimp only
    rw [h.optics_D θ hq,h.V_pair ((P.mem_patch θ).mp hq).1,inv_mul_cancel_left₀ (hb0 q hq)]
  have hd := (Patch.dot_congr ϑ h0 hq).symm.trans
    (Patch.dot_along ϑ (h.optics θ).smooth_u (.const ((0:ℝ),X)) hq)
  have hb : dot ϑ (fun q => P.b U q.1 (angle θ q.2)) (p,extChartAt (𝓡 2) θ θ) =
      angularD (fun ν => P.b U p ν) θ v :=
    P.dot_velocity (f := fun p ν => P.b U p ν) θ hp (h.smooth_b θ) v
  have hV := Patch.dot_apply₂ ϑ hh (h.smooth_V θ) (.const X) hq
  rw [Patch.dot_lift,Patch.dot_const,h.dot_V hp θ v,map_zero,add_zero,zero_apply,zero_apply,
    zero_add] at hV
  have hf : (h.optics θ).D (dot ϑ (h.optics θ).u) (p,extChartAt (𝓡 2) θ θ) =
      -fderivWithin ℝ (fun q => P.f U q θ v) P.slab p := by
    rw [← fderivWithin_fun_neg (P.unique _ hp)]
    exact fderivWithin_congr (fun z hz => h.dot_u hz θ v) (h.dot_u hp θ v)
  rw [Patch.dot_neg ϑ (hc.mul hw) hq,Patch.dot_mul ϑ hc hw hq,
    Patch.dot_inv ϑ (h.smooth_b θ) hq hb0,Patch.dot_const,map_zero,zero_add,hb,hV] at hd
  have hh := hd.trans (DFunLike.congr_fun hf ((0:ℝ),X))
  simp only [angle_self,neg_apply] at hh
  rw [← neg_inj.mp hh]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  ring

/-- The differential of the optical map in round orthonormal coordinates. -/
theorem Phase.labels_slope (e : AngularBasis θ) (X : Space) (i : Fin 3) :
    labelIso e (fderiv ℝ (Ψ U p.1 θ) p.2 X) i =
      P.h p (rows (P.b U p θ) (fun i => angularD (fun ν => P.b U p ν) θ (e i)) (P.V U p θ)
        (fun i => P.W U p θ (e i)) i) X := by
  have hs : ContDiff ℝ ∞ (Ψ U p.1 θ) := (h.smooth_map θ).spatial hp.1
  have hd : HasFDerivAt (Ψ U p.1 θ) (fderiv ℝ (Ψ U p.1 θ) p.2) p.2 :=
    (hs.differentiable (by simp) p.2).hasFDerivAt
  let A : PhaseSpace θ →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp
      (labelIso e).toContinuousLinearEquiv.toContinuousLinearMap
  have ha : HasFDerivAt (fun x => labelIso e (Ψ U p.1 θ x) i)
      (A.comp (fderiv ℝ (Ψ U p.1 θ) p.2)) p.2 := A.hasFDerivAt.comp p.2 hd
  change A.comp (fderiv ℝ (Ψ U p.1 θ) p.2) X = _
  refine Fin.cases (motive := fun i => ∀ L : Space →L[ℝ] ℝ,
    HasFDerivAt (fun x => labelIso e (Ψ U p.1 θ x) i) L p.2 → L X = P.h p (rows (P.b U p θ)
      (fun i => angularD (fun ν => P.b U p ν) θ (e i)) (P.V U p θ)
      (fun i => P.W U p θ (e i)) i) X) ?_ (fun i => ?_) i _ ha
  · intro L hL
    simp only [labelIso_zero] at hL
    have h1 := P.slice_deriv ((h.smooth_on θ).differentiableOn (by simp) p hp) hp
    rw [hL.unique h1]
    change P.dU U p θ (0,X) = P.h p ((P.b U p θ)⁻¹ • P.V U p θ) X
    rw [map_smul,smul_apply,h.V_pair hp,smul_eq_mul,inv_mul_cancel_left₀ (h.b_pos hp θ).ne']
  · intro L hL
    simp only [labelIso_succ] at hL
    have h1 := P.slice_deriv ((h.smooth_f θ (e i)).differentiableOn (by simp) p hp) hp
    rw [hL.unique h1]
    exact h.label_slope hp θ (e i) X

end Rows

section Rows
variable {X : Type*} [AddCommGroup X] [Module ℝ X] {B : LinearMap.BilinForm ℝ X}

/-- The adjoint of the map with rows r. -/
def rowAdjoint (r : Fin 3 → X) : Space →ₗ[ℝ] X :=
  ∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).toLinearMap.smulRight (r i)

theorem rowAdjoint_apply (r : Fin 3 → X) (y : Space) : rowAdjoint r y = ∑ i, y i • r i := by
  simp [rowAdjoint]

theorem rowAdjoint_pair {r : Fin 3 → X} {A : X →ₗ[ℝ] Space} (hA : ∀ x i, A x i = B (r i) x)
    (y : Space) (x : X) : B (rowAdjoint r y) x = ⟪y,A x⟫ := by
  rw [rowAdjoint_apply,map_sum,LinearMap.sum_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,LinearMap.smul_apply,hA,smul_eq_mul]
  exact mul_comm _ _

theorem rowAdjoint_map {r : Fin 3 → X} {A : X →ₗ[ℝ] Space} (hA : ∀ x i, A x i = B (r i) x)
    (y : Space) : A (rowAdjoint r y) - y = euclideanOperator (gram B r - 1) y := by
  ext i
  rw [PiLp.sub_apply,hA,rowAdjoint_apply,map_sum,euclideanOperator_apply]
  change _ = ((gram B r - 1).mulVec y.ofLp) i
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,Pi.sub_apply]
  change _ = ∑ k, gram B r i k * y k - y i
  refine congrArg (fun z : ℝ => z - y i) (Finset.sum_congr rfl fun k _ => ?_)
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

end Rows

/-- Lemma `st:fd119-1:slice-metric`. The norms are those of `g(t)` in the source and of
`e_ω` in the target, and the bounds hold at every point. -/
theorem slice_metric (h : Phase P U) {t : ℝ} (ht : t ∈ I) (θ : Sphere) {η : ℝ}
    (hη : η ∈ Icc (0:ℝ) (1/1000)) (e : Space ≃ₘ[ℝ] PhaseSpace θ) (he : ⇑e = Ψ U t θ)
    (hb : ∀ x, |P.b U (t,x) θ - 1| + ‖angularD (fun ν => P.b U (t,x) ν) θ‖ ≤ 11 * η)
    (hG : ∀ x, P.gramDefect U (t,x) θ ≤ 6 * η) :
    (∀ x X, ‖fderiv ℝ e x X‖ ≤ √(1 + 110 * η) * P.length (t,x) X) ∧
    (∀ y Y, P.length (t,e.symm y) (fderiv ℝ e.symm y Y) ≤ (√(1 - 110 * η))⁻¹ * ‖Y‖) ∧
    ∀ y Y Z, |P.h (t,e.symm y) (fderiv ℝ e.symm y Y) (fderiv ℝ e.symm y Z) - roundLabel Y Z| ≤
      128 * η * ‖Y‖ * ‖Z‖ := by
  obtain ⟨-,a,-,-⟩ := exists_smoothFrame θ
  let A (x : Space) : Space →ₗ[ℝ] Space :=
    (labelIso (a θ)).toLinearEquiv.toLinearMap ∘ₗ (fderiv ℝ e x).toLinearMap
  let r (x : Space) : Fin 3 → Space := rows (P.b U (t,x) θ)
    (fun i => angularD (fun ν => P.b U (t,x) ν) θ (a θ i)) (P.V U (t,x) θ)
    (fun i => P.W U (t,x) θ (a θ i))
  let B (x : Space) : LinearMap.BilinForm ℝ Space := (P.h (t,x)).toBilinForm
  have hp (x : Space) : (t,x) ∈ P.slab := ⟨ht,mem_univ _⟩
  have hA (x X : Space) (i : Fin 3) : A x X i = B x (r x i) X := by
    change labelIso (a θ) (fderiv ℝ e x X) i = _
    rw [he]
    exact h.labels_slope (hp x) θ (a θ) X i
  have hn (x X : Space) : ‖A x X‖ = ‖fderiv ℝ e x X‖ := (labelIso (a θ)).norm_map _
  have hs (x : Space) (X Y : Space) : B x X Y = B x Y X := P.h_symm (hp x) X Y
  have h0 (x : Space) (X : Space) : 0 ≤ B x X X := P.h_nonneg (hp x) X
  have hδ : 0 ≤ 110 * η := by linarith [hη.1]
  have hδ' : 110 * η < 1 := by linarith [hη.2]
  have hg (x y : Space) : ‖A x (rowAdjoint (r x) y) - y‖ ≤ 110 * η * ‖y‖ := by
    rw [rowAdjoint_map (hA x)]
    have ho : ‖euclideanOperator (gram (B x) (r x) - 1)‖ ≤ 10 * (11 * η) := by
      refine near_one (hs x) (h.V_unit (hp x) θ) (fun i => h.W_screen (hp x) θ (a θ i))
        (by linarith [hη.1]) (by linarith [hη.2])
        ((le_add_of_nonneg_right (norm_nonneg _)).trans (hb x)) (fun i => ?_) fun i k => ?_
      · refine (Real.norm_eq_abs _).ge.trans (((angularD _ θ).le_opNorm (a θ i)).trans ?_)
        rw [(a θ).orthonormal.1 i,mul_one]
        exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hb x)
      · have hv := Product.gramDefect_apply (P := P) (U := U) (p := (t,x)) (θ := θ) (a θ i) (a θ k)
        rw [(a θ).orthonormal.1 i,(a θ).orthonormal.1 k,mul_one,mul_one,
          orthonormal_iff_ite.mp (a θ).orthonormal i k] at hv
        exact hv.trans ((hG x).trans (by linarith [hη.1]))
    refine ((euclideanOperator _).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (ho.trans_eq (by ring)) (norm_nonneg _))
  have hi (x : Space) : Function.Injective (A x) := by
    refine (labelIso (a θ)).injective.comp fun X Y hXY => ?_
    have h1 := congrArg (fderiv ℝ e.symm (e x)) hXY
    exact ((inverse_differential e x X).symm.trans h1).trans (inverse_differential e x Y)
  have hpair (x : Space) := rowAdjoint_pair (hA x)
  have hD (y Y : PhaseSpace θ) : fderiv ℝ e (e.symm y) (fderiv ℝ e.symm y Y) = Y :=
    inverse_differential e.symm y Y
  have hD' (y Y : PhaseSpace θ) : A (e.symm y) (fderiv ℝ e.symm y Y) = labelIso (a θ) Y :=
    congrArg (labelIso (a θ)) (hD y Y)
  refine ⟨fun x X => ?_,fun y Y => ?_,fun y Y Z => ?_⟩
  · have h1 := forward (hs x) (h0 x) hδ (hpair x) (hg x) X
    rw [hn] at h1
    rw [Product.length,← Real.sqrt_mul (by linarith)]
    exact Real.le_sqrt_of_sq_le h1
  · have h1 := backward (hi (e.symm y)) hδ' (hpair (e.symm y)) (hg (e.symm y))
      (fderiv ℝ e.symm y Y)
    rw [hn,hD] at h1
    refine (Real.sqrt_le_sqrt h1).trans_eq ?_
    rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),div_eq_inv_mul]
  · have h1 := defect (hi (e.symm y)) hδ' (hpair (e.symm y)) (hg (e.symm y)) hδ
      (fderiv ℝ e.symm y Y) (fderiv ℝ e.symm y Z)
    rw [hD',hD',← roundLabel_eq,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map] at h1
    have h2 : 110 * η / (1 - 110 * η) ≤ 128 * η := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [hη.1,hη.2]
    refine h1.trans ?_
    gcongr

/-- The comparison of the transported metric with `e_ω` used by the callers. -/
theorem slice_comparison (h : Phase P U) {t : ℝ} (ht : t ∈ I) (θ : Sphere) {η : ℝ}
    (hη : η ∈ Icc (0:ℝ) (1/1000)) (e : Space ≃ₘ[ℝ] PhaseSpace θ) (he : ⇑e = Ψ U t θ)
    (hb : ∀ x, |P.b U (t,x) θ - 1| + ‖angularD (fun ν => P.b U (t,x) ν) θ‖ ≤ 11 * η)
    (hG : ∀ x, P.gramDefect U (t,x) θ ≤ 6 * η) (y Y : PhaseSpace θ) :
    1/2 * ‖Y‖^2 ≤ P.h (t,e.symm y) (fderiv ℝ e.symm y Y) (fderiv ℝ e.symm y Y) ∧
      P.h (t,e.symm y) (fderiv ℝ e.symm y Y) (fderiv ℝ e.symm y Y) ≤ 2 * ‖Y‖^2 := by
  have hd := abs_le.mp ((slice_metric h ht θ hη e he hb hG).2.2 y Y Y)
  rw [roundLabel_self] at hd
  have hs : 128 * η * ‖Y‖ * ‖Y‖ ≤ 1/2 * ‖Y‖^2 := by
    nlinarith [sq_nonneg ‖Y‖,hη.2]
  constructor <;> nlinarith [hd.1,hd.2,sq_nonneg ‖Y‖]

end Curvature.Optical.NormalizedPhase
