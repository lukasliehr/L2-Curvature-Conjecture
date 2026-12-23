import Curvature.Strategy.FaceRecords.Basic
import Curvature.Strategy.Provisional.CapJacobian
import Curvature.Strategy.Provisional.CapProjections
import Curvature.Strategy.Provisional.Transition
import Curvature.Optical.InitialCap.Defects
import Curvature.Optical.InitialCap.Lapse

/-!
# Comparison by two in both transported label spaces

`st:fd152-4:comparison`. The angular metric is close to the identity by the face records. At the cap
the graph metric is close to the identity, since `D_xv_σ` is close to `σω` and the physical metric
is close to the Euclidean one. The transition between the labels doesn't depend on the time, so the
graph metric stays close to its value on the cap.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Manifold Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.NormalData (Event Sign)
open Optical.NormalizedPhase (join join_norm)
open Parabolic (spatialDeriv)
open RicciCoordinates (form)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-- Two quadratic forms close to `U` and to `U + a² - b²`. -/
private theorem quadratic_near {g W U m δ a b : ℝ} (hU : 0 ≤ U) (hm₀ : 0 ≤ m) (hδ₀ : 0 ≤ δ)
    (hδ : δ ≤ 1/6) (hm : |g - U| ≤ m * U) (hW : W - U = a^2 - b^2) (hb : b^2 ≤ U)
    (hab : |a - b| ≤ δ * √U) : |g - W| ≤ 2*(m + 3*δ) * W := by
  have hs := Real.sqrt_nonneg U
  have hsq := Real.sq_sqrt hU
  have hb' : |b| ≤ √U := Real.abs_le_sqrt hb
  have h₁ : |a + b| ≤ 3 * √U := by
    have h : a + b = (a - b) + 2*b := by ring
    rw [h]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_two]
    nlinarith
  have h₂ : |W - U| ≤ 3*δ*U := by
    have h : a^2 - b^2 = (a - b)*(a + b) := by ring
    rw [hW,h,abs_mul]
    refine (mul_le_mul hab h₁ (abs_nonneg _) (by positivity)).trans_eq ?_
    linear_combination 3*δ*hsq
  have h₃ : U ≤ 2*W := by nlinarith [(abs_le.mp h₂).1]
  have h₄ : |g - W| ≤ (m + 3*δ)*U := by
    have h : g - W = (g - U) - (W - U) := by ring
    rw [h]
    exact (abs_sub _ _).trans ((add_le_add hm h₂).trans_eq (by ring))
  refine h₄.trans ((mul_le_mul_of_nonneg_left h₃ (by positivity)).trans_eq (by ring))

section Labels
variable {S Λ : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ}

/-- The graph metric is the image of the angular metric under the transition of time zero. -/
theorem LabelCharts.graph_metric (L : LabelCharts h) (σ : Sign) (θ : Sphere) {t : ℝ}
    (ht : t ∈ Icc 0 S) (q v w : FaceLabels) : (L.graphChart σ θ).metric (t,q) v w =
      (L.angularChart σ θ).metric (t,L.transition σ θ 0 q)
        (fderiv ℝ (L.transition σ θ 0) q v) (fderiv ℝ (L.transition σ θ 0) q w) := by
  have he : (fun y => (L.angularChart σ θ).X (t,y)) ∘ L.transition σ θ 0 =
      fun q => (L.graphChart σ θ).X (t,q) := funext fun q => L.angular_transition σ θ ht q
  have hd := ((((L.angularChart σ θ).smooth.spatial ht).differentiable (by simp)
    (L.transition σ θ 0 q)).hasFDerivAt).comp q
      (((L.transition σ θ 0).contDiff.differentiable (by simp) q).hasFDerivAt)
  rw [he] at hd
  have h₁ (v : FaceLabels) : spatialDeriv (L.graphChart σ θ).X (t,q) v =
      spatialDeriv (L.angularChart σ θ).X (t,L.transition σ θ 0 q)
        (fderiv ℝ (L.transition σ θ 0) q v) := DFunLike.congr_fun hd.fderiv v
  rw [FaceChart.metric_apply,FaceChart.metric_apply,h₁,h₁]
  exact congrArg (fun x => T.slab.slice (t,x) _ _) (congrFun he q).symm

/-- The Euclidean coordinates of a tangent vector in the graph labels on the cap. -/
theorem LabelCharts.graph_length (L : LabelCharts h) (σ : Sign) (θ : Sphere) (q w : FaceLabels) :
    ‖w.2‖^2 = ‖spatialDeriv (L.graphChart σ θ).X (0,q) w‖^2 -
      ⟪θ.val,spatialDeriv (L.graphChart σ θ).X (0,q) w⟫^2 := by
  set x := (L.graphChart σ θ).X (0,q)
  set u := spatialDeriv (L.graphChart σ θ).X (0,q) w
  let a := L.plane σ θ
  let M : Space →L[ℝ] R₂ := a.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (planeAt θ).orthogonalProjectionOnto
  have h₀ := (L.graphChart σ θ).inverse_deriv (zero_time T) q w
  have he : (fun x => (L.graphChart σ θ).inverse (0,x)) =
      fun x => (T.v σ (0,x) θ,M x) := funext fun x => by
    refine (L.graph_symm σ θ 0 (zero_time T) x).trans ?_
    rw [h.back_zero]
    exact Prod.ext rfl (planeCoordinates_eq a x)
  have hd : HasFDerivAt (fun x => (L.graphChart σ θ).inverse (0,x))
      (fderiv ℝ (fun x => (L.graphChart σ θ).inverse (0,x)) x) x :=
    ((((L.graphChart σ θ).slices.smooth.spatial (zero_time T)).differentiable
      (by simp)) x).hasFDerivAt
  have h₁ := hd.snd
  have h₂ : HasFDerivAt (fun x => ((L.graphChart σ θ).inverse (0,x)).2) M x := by
    have he' : (fun x => ((L.graphChart σ θ).inverse (0,x)).2) = M :=
      funext fun x => congrArg Prod.snd (congrFun he x)
    rw [he']
    exact M.hasFDerivAt
  have h₃ : w.2 = M u := by
    rw [← congrArg Prod.snd h₀]
    exact DFunLike.congr_fun (h₁.unique h₂) u
  have h₄ : ‖M u‖ = ‖(planeAt θ).orthogonalProjectionOnto u‖ := a.repr.norm_map _
  have h₅ := splittingMap_norm (norm_eq_of_mem_sphere θ) (Angular.planeAt_eq θ) u
  have h₆ := WithLp.prod_norm_sq_eq_of_L2 (splittingMap θ.val (planeAt θ) u)
  rw [h₅,splittingMap_apply] at h₆
  change ‖u‖^2 = ‖-⟪θ.val,u⟫‖^2 + ‖(planeAt θ).orthogonalProjectionOnto u‖^2 at h₆
  rw [h₃,h₄,h₆,norm_neg,Real.norm_eq_abs,sq_abs]
  ring

/-- A quadratic form with relative error at most one half is comparable by two. -/
private theorem two_sided {g W : ℝ} (hW : 0 ≤ W) (h : |g - W| ≤ 1/2 * W) :
    (2:ℝ)⁻¹ * W ≤ g ∧ g ≤ 2 * W := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  exact ⟨by linarith,by linarith⟩

variable {σ : Sign} {θ : Sphere}

/-- A metric near the identity by one half is comparable by two. -/
theorem FaceChart.NearIdentity.comparison {C : FaceChart T σ θ} {r : ℝ} (H : C.NearIdentity r)
    (hr : r ≤ 1/2) : C.Comparison 2 := by
  intro t ht q w
  have h₁ := H t ht q w w
  have h₂ := join_norm w
  rw [real_inner_self_eq_norm_sq,← pow_two,← pow_two,h₂] at h₁
  have h₀ : 0 ≤ w.1^2 + ‖w.2‖^2 := by positivity
  exact two_sided h₀ (h₁.trans (mul_le_mul_of_nonneg_right hr h₀))

/-- The restriction of a comparable chart metric to the section planes. -/
theorem FaceChart.Comparison.section_plane {C : FaceChart T σ θ} {D : ℝ} (H : C.Comparison D)
    {t : ℝ} (ht : t ∈ Icc 0 S) (c : ℝ) (y e : R₂) :
    D⁻¹ * ‖e‖^2 ≤ C.metric (t,(c,y)) (0,e) (0,e) ∧
      C.metric (t,(c,y)) (0,e) (0,e) ≤ D * ‖e‖^2 := by
  have h := H t ht (c,y) (0,e)
  rwa [show ((0:ℝ),e).1 = 0 from rfl,zero_pow two_ne_zero,zero_add] at h

/-- The graph metric on the cap in terms of the defects of the metric, the null lapse and the
normal. -/
theorem LabelCharts.cap_near (L : LabelCharts h) (σ : Sign) (θ : Sphere) {m ε : ℝ}
    (hm : ∀ x a b : Space, |T.slab.slice (0,x) a b - ⟪a,b⟫| ≤ m * ‖a‖ * ‖b‖) (hm₀ : 0 ≤ m)
    (hb : ∀ x, |T.b σ (0,x) θ - 1| ≤ ε) (hV : ∀ x, ‖T.V σ (0,x) θ - σ.val • θ.val‖ ≤ ε)
    (_ : ε ≤ 1/2) (hδ : 4*m + 5*ε ≤ 1/6) (q w : FaceLabels) :
    |(L.graphChart σ θ).metric (0,q) w w - (w.1^2 + ‖w.2‖^2)| ≤
      2 * (m + 3*(4*m + 5*ε)) * (w.1^2 + ‖w.2‖^2) := by
  have h0 := zero_time T
  set x := (L.graphChart σ θ).X (0,q) with hx
  set u := spatialDeriv (L.graphChart σ θ).X (0,q) w with hu
  have hp : ((0:ℝ),x).1 ∈ Icc 0 S := h0
  have hε₀ : 0 ≤ ε := (abs_nonneg _).trans (hb x)
  have hU : √(‖u‖^2) = ‖u‖ := Real.sqrt_sq (norm_nonneg _)
  have hθ : ‖θ.val‖ = 1 := norm_eq_of_mem_sphere θ
  have hσ : σ.val^2 = 1 := by rcases σ.property with h | h <;> rw [h] <;> norm_num
  have hσ' : ‖σ.val • θ.val‖ = 1 := by
    rw [norm_smul,hθ,mul_one,Real.norm_eq_abs]
    exact Dispersive.Rays.TransportedDatum.sign_abs σ
  have hbx := T.b_pos hp (σ := σ) (θ := θ)
  have hb₁ : (T.b σ (0,x) θ)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hbx two_pos]
    linarith [(abs_le.mp (hb x)).1]
  have hb₂ : |(T.b σ (0,x) θ)⁻¹ - 1| ≤ 2*ε := by
    have he : (T.b σ (0,x) θ)⁻¹ - 1 = (T.b σ (0,x) θ)⁻¹ * -(T.b σ (0,x) θ - 1) := by
      field_simp
      ring
    rw [he,abs_mul,abs_neg,abs_of_pos (inv_pos.mpr hbx)]
    exact mul_le_mul hb₁ (hb x) (abs_nonneg _) zero_le_two
  have hV₁ : ‖T.V σ (0,x) θ‖ ≤ 2 := by
    have h₁ := norm_add_le (T.V σ (0,x) θ - σ.val • θ.val) (σ.val • θ.val)
    rw [sub_add_cancel,hσ'] at h₁
    linarith [hV x]
  -- the differential of the phase
  have ha : w.1 = (T.b σ (0,x) θ)⁻¹ * T.slab.slice (0,x) (T.V σ (0,x) θ) u := by
    have h₁ := (L.graphChart σ θ).momentum_deriv h0 q w
    have h₂ : T.slab.slice (0,x) (T.V σ (0,x) θ) u =
        T.b σ (0,x) θ * T.slab.slice (0,x) (T.raised σ (0,x) θ) u :=
      DFunLike.congr_fun (map_smul (T.slab.slice (0,x)) (T.b σ (0,x) θ) (T.raised σ (0,x) θ)) u
    rw [h₂,T.slice_pair_raised hp,← mul_assoc,inv_mul_cancel₀ hbx.ne',one_mul]
    exact h₁.symm
  have hab : |w.1 - ⟪σ.val • θ.val,u⟫| ≤ (4*m + 5*ε) * √(‖u‖^2) := by
    have he : w.1 - ⟪σ.val • θ.val,u⟫ =
        (T.b σ (0,x) θ)⁻¹ * (T.slab.slice (0,x) (T.V σ (0,x) θ) u - ⟪T.V σ (0,x) θ,u⟫) +
          ((T.b σ (0,x) θ)⁻¹ - 1) * ⟪T.V σ (0,x) θ,u⟫ +
            ⟪T.V σ (0,x) θ - σ.val • θ.val,u⟫ := by
      rw [inner_sub_left,ha]
      ring
    have h₁ : |(T.b σ (0,x) θ)⁻¹ *
        (T.slab.slice (0,x) (T.V σ (0,x) θ) u - ⟪T.V σ (0,x) θ,u⟫)| ≤ 4*m*‖u‖ := by
      rw [abs_mul,abs_of_pos (inv_pos.mpr hbx)]
      refine (mul_le_mul hb₁ (hm x _ u) (abs_nonneg _) zero_le_two).trans ?_
      have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV₁ hm₀) (norm_nonneg u)
      linarith
    have h₂ : |((T.b σ (0,x) θ)⁻¹ - 1) * ⟪T.V σ (0,x) θ,u⟫| ≤ 4*ε*‖u‖ := by
      rw [abs_mul]
      refine (mul_le_mul hb₂ ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hV₁ (norm_nonneg u))) (abs_nonneg _)
          (by positivity)).trans_eq ?_
      ring
    have h₃ : |⟪T.V σ (0,x) θ - σ.val • θ.val,u⟫| ≤ ε*‖u‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hV x) (norm_nonneg u))
    rw [he,hU]
    refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_)
    ring
  have hl := L.graph_length σ θ q w
  have hs : ⟪σ.val • θ.val,u⟫^2 = ⟪θ.val,u⟫^2 := by
    rw [real_inner_smul_left,mul_pow,hσ,one_mul]
  have hg : (L.graphChart σ θ).metric (0,q) w w = T.slab.slice (0,x) u u :=
    (L.graphChart σ θ).metric_apply _ _ _
  refine quadratic_near (sq_nonneg ‖u‖) hm₀ (by positivity) hδ ?_ ?_ ?_ hab
  · rw [hg,← real_inner_self_eq_norm_sq u]
    refine (hm x u u).trans_eq ?_
    rw [real_inner_self_eq_norm_sq]
    ring
  · rw [hl,hs]
    ring
  · rw [hs]
    have h₁ := abs_real_inner_le_norm θ.val u
    rw [hθ,one_mul] at h₁
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h₁ 2)

/-- The change of the graph metric along the rays, by the closeness of the angular metric to the
identity. -/
theorem LabelCharts.graph_change (L : LabelCharts h) (σ : Sign) (θ : Sphere) {r D : ℝ}
    (hr : 0 ≤ r) (H : (L.angularChart σ θ).NearIdentity r)
    (hD : ∀ q w, ‖join (fderiv ℝ (L.transition σ θ 0) q w)‖ ≤ D * ‖join w‖)
    {t : ℝ} (ht : t ∈ Icc 0 S) (q w : FaceLabels) :
    |(L.graphChart σ θ).metric (t,q) w w - (L.graphChart σ θ).metric (0,q) w w| ≤
      2 * r * D^2 * (w.1^2 + ‖w.2‖^2) := by
  set e := fderiv ℝ (L.transition σ θ 0) q w
  have h₁ := H t ht (L.transition σ θ 0 q) e e
  have h₂ := H 0 (zero_time T) (L.transition σ θ 0 q) e e
  rw [L.graph_metric σ θ ht,L.graph_metric σ θ (zero_time T)]
  have h₃ : ‖join e‖ * ‖join e‖ ≤ D^2 * (w.1^2 + ‖w.2‖^2) := by
    rw [← join_norm w,← mul_pow,← pow_two]
    exact pow_le_pow_left₀ (norm_nonneg _) (hD q w) 2
  have h₄ := mul_le_mul_of_nonneg_left h₃ hr
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

end Labels

section Record
variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- **Lemma** `st:fd152-4:comparison`. For fixed constants there is a threshold for the size `η`
below which the full slice metrics in the graph and angular labels of every face record and their
restrictions to the section planes lie between `I/2` and `2I`. -/
theorem label_comparison (P : Choices p) (k : RecordConstants) : ∃ a : ℝ, 0 < a ∧
    ∀ {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {S d : ℝ} {z : Sizes}
      {I : Inputs P D hs S d z} (F : FaceRecords k I), z.η ≤ a → ∀ (σ : Sign) (θ : Sphere),
        (F.labels.graphChart σ θ).Comparison 2 ∧ (F.labels.angularChart σ θ).Comparison 2 ∧
          ∀ t ∈ Icc 0 S, ∀ (c : ℝ) (y e : R₂),
            ((2:ℝ)⁻¹ * ‖e‖^2 ≤ (F.labels.graphChart σ θ).metric (t,(c,y)) (0,e) (0,e) ∧
              (F.labels.graphChart σ θ).metric (t,(c,y)) (0,e) (0,e) ≤ 2 * ‖e‖^2) ∧
            ((2:ℝ)⁻¹ * ‖e‖^2 ≤ (F.labels.angularChart σ θ).metric (t,(c,y)) (0,e) (0,e) ∧
              (F.labels.angularChart σ θ).metric (t,(c,y)) (0,e) (0,e) ≤ 2 * ‖e‖^2) := by
  obtain ⟨B,hB,hlow⟩ := InitialCap.physical_low p
  have hE : 0 < k.initial := zero_lt_one.trans_le k.one_initial
  have hL : 0 < k.label := zero_lt_one.trans_le k.one_label
  have hD : 1 ≤ k.chart := k.one_chart
  have hD₂ : 1 ≤ k.chart^2 := one_le_pow₀ hD
  let M := 26*B + 30*k.initial + 2*k.label*k.chart^2
  have hM : 0 < M := by positivity
  refine ⟨1/(2*M),by positivity,fun {D hs S d z I} F hz σ θ => ?_⟩
  have hη : 0 < z.η := z.m_mem.1.trans_le z.m_le
  have hMz : M*z.η ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_left hz hM.le
    refine h.trans_eq ?_
    field_simp
  have hin : D.d.η.toReal ≤ z.η := I.input
  have hin₀ : 0 ≤ D.d.η.toReal := ENNReal.toReal_nonneg
  have hBz : 0 ≤ B*z.η := by positivity
  have hEz : 0 ≤ k.initial*z.η := by positivity
  have hLz : 0 ≤ k.label*z.η := by positivity
  have hLD : k.label*z.η ≤ k.label*z.η*k.chart^2 := le_mul_of_one_le_right hLz hD₂
  have hsum : 26*(B*z.η) + 30*(k.initial*z.η) + 2*(k.label*z.η*k.chart^2) ≤ 1/2 := by
    refine Eq.trans_le ?_ hMz
    change _ = (26*B + 30*k.initial + 2*k.label*k.chart^2)*z.η
    ring
  have ha : (F.labels.angularChart σ θ).Comparison 2 :=
    (F.metric σ θ).comparison (by linarith)
  have hm (x a b : Space) :
      |I.transported.slab.slice (0,x) a b - ⟪a,b⟫| ≤ B*z.η*‖a‖*‖b‖ := by
    have h₁ : I.transported.slab.slice (0,x) = form (D.h x) := I.initial.metric x
    rw [h₁]
    refine (InitialCap.form_near (D.h x) a b).trans ?_
    have h₂ := ((hlow D).1 x).trans (mul_le_mul_of_nonneg_left hin hB.le)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)) (norm_nonneg _)
  have hC : k.initial*D.d.η.toReal ≤ k.initial*z.η := mul_le_mul_of_nonneg_left hin hE.le
  have hcap := F.labels.cap_near σ θ hm hBz
    (fun x => (F.caps.pointwise σ θ x).1.trans hC)
    (fun x => (F.caps.pointwise σ θ x).2.2.2.trans hC) (by linarith) (by linarith)
  have hg : (F.labels.graphChart σ θ).Comparison 2 := fun t ht q w => by
    have h₁ := F.labels.graph_change σ θ hLz (F.metric σ θ)
      (fun q w => F.comparison.transition σ θ 0 (zero_time I.transported) q w) ht q w
    have h₂ := hcap q w
    have h₀ : 0 ≤ w.1^2 + ‖w.2‖^2 := by positivity
    refine two_sided h₀ ?_
    have he : (F.labels.graphChart σ θ).metric (t,q) w w - (w.1^2 + ‖w.2‖^2) =
        ((F.labels.graphChart σ θ).metric (t,q) w w -
          (F.labels.graphChart σ θ).metric (0,q) w w) +
            ((F.labels.graphChart σ θ).metric (0,q) w w - (w.1^2 + ‖w.2‖^2)) := by ring
    rw [he]
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ h₀
    refine Eq.trans_le ?_ hsum
    ring
  exact ⟨hg,ha,fun t ht c y e => ⟨hg.section_plane ht c y e,ha.section_plane ht c y e⟩⟩

end Record

end Curvature.Strategy.Provisional
