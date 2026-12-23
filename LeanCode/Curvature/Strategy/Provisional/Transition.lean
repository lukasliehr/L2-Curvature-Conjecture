import Curvature.Analysis.GlobalInverse
import Curvature.Optical.FixedFace.Traces.Labels
import Curvature.Strategy.Provisional.Labels

/-!
# Comparison on a face with two transported charts

Lemma `st:fe152-1:transition`. Both charts are transported from time zero by the same flow, so
`(X^a_t)⁻¹X^g_t = (X^a_0)⁻¹X^g_0` and the first label is preserved. On a face this is a planar
diffeomorphism `Z` with `D⁻² ≤ |det DZ| ≤ D²`, which permutes the rays and changes the norms of the
time maxima by the factor `D` at most.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Optical
open Optical.FixedFace.Traces.Labels (chart_norms_continuous mixed rayTime_sup)
open Optical.NormalData (Event Sign)
open Optical.NormalizedPhase (join join_norm)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S Λ : ℝ} {T : TransportedDatum S} {σ : Sign} {θ : Sphere}

/-- The part of the face `{v_σ = c}` over the time interval `[0,r]`. -/
def faceSet (T : TransportedDatum S) (σ : Sign) (θ : Sphere) (c r : ℝ) : Set Event :=
  {p | p.1 ∈ Icc 0 r ∧ T.v σ p θ = c}

namespace FaceChart

variable (C : FaceChart T σ θ) {c r : ℝ} {m : Event → ℝ}

theorem face_mem (hr : r ≤ S) {p : ℝ × R₂} (hp : p.1 ∈ Icc 0 r) :
    C.face c p ∈ faceSet T σ θ c r := ⟨hp,C.level p.1 ⟨hp.1,hp.2.trans hr⟩ _⟩

/-- A magnitude continuous on the face is continuous in the labels. -/
theorem magnitude_continuous (hr : r ≤ S) (hm : ContinuousOn m (faceSet T σ θ c r)) :
    ContinuousOn (fun p => m (C.face c p)) (Icc 0 r ×ˢ univ) :=
  hm.comp ((C.face_continuousOn c).mono (prod_mono_left (Icc_subset_Icc_right hr)))
    fun _ hp => C.face_mem hr hp.1

theorem ray_continuous (hr : r ≤ S) (hm : ContinuousOn m (faceSet T σ θ c r)) (y : R₂) :
    ContinuousOn (fun t => m (C.face c (t,y))) (Icc 0 r) :=
  (C.magnitude_continuous hr hm).comp (Continuous.prodMk_left y).continuousOn
    fun _ ht => ⟨ht,mem_univ _⟩

/-- For a continuous magnitude the norm of the time maxima is the mixed norm `L²_yL^∞_t`. -/
theorem maxNorm_eq (h0 : 0 ≤ r) (hr : r ≤ S) (hm : ContinuousOn m (faceSet T σ θ c r)) :
    C.maxNorm c r m = mixed r 2 ⊤ fun p => m (C.face c p) := by
  refine congrArg (fun f => eLpNorm f 2 volume) (funext fun y => ?_)
  exact (iSup_congr fun t => iSup_congr fun _ => (Real.enorm_eq_ofReal_abs _).symm).trans
    (rayTime_sup h0 (C.ray_continuous hr hm y)).symm

end FaceChart

namespace LabelCharts

variable {h : UniformDatum T Λ} (L : LabelCharts h) (σ : Sign) (θ : Sphere) {t : ℝ}

/-- The spacetime lifts of both charts and their inverses are jointly smooth up to the caps. -/
theorem lifts_smooth : Slab.Smooth (Icc 0 S) (fun p => L.graph σ θ p.1 p.2) ∧
    Slab.Smooth (Icc 0 S) (fun p : Event => (L.graph σ θ p.1).symm p.2) ∧
    Slab.Smooth (Icc 0 S) (fun p => L.angular σ θ p.1 p.2) ∧
    Slab.Smooth (Icc 0 S) (fun p : Event => (L.angular σ θ p.1).symm p.2) :=
  ⟨(L.graphChart σ θ).slices.inverse_smooth,(L.graphChart σ θ).slices.smooth,
    (L.angularChart σ θ).slices.inverse_smooth,(L.angularChart σ θ).slices.smooth⟩

/-- The transition is independent of the time. -/
theorem transition_time (ht : t ∈ Icc 0 S) (q : FaceLabels) :
    L.transition σ θ t q = L.transition σ θ 0 q := by
  have hg : h.back σ θ (t,L.graph σ θ t q) = L.graph σ θ 0 q := by
    have he : L.graph σ θ t q = h.flow σ θ (t,L.graph σ θ 0 q) :=
      (L.graphChart σ θ).transport (h.isFlow σ θ) ht q
    rw [he,(h.isFlow σ θ).left t ht]
  change (L.angular σ θ t).symm (L.graph σ θ t q) = (L.angular σ θ 0).symm (L.graph σ θ 0 q)
  rw [L.angular_symm σ θ t ht,angularLabels_back h σ _ ht,hg,L.angular_symm σ θ 0 (zero_time T)]

theorem angular_transition (ht : t ∈ Icc 0 S) (q : FaceLabels) :
    L.angular σ θ t (L.transition σ θ 0 q) = L.graph σ θ t q := by
  rw [← L.transition_time σ θ ht q]
  exact (L.angular σ θ t).apply_symm_apply _

/-- The transition preserves the level. -/
theorem transition_fst (q : FaceLabels) : (L.transition σ θ 0 q).1 = q.1 :=
  ((L.angularChart σ θ).inverse_fst (zero_time T) (L.graph σ θ 0 q)).trans
    ((L.graphChart σ θ).level 0 (zero_time T) q)

theorem transition_symm_fst (q : FaceLabels) : ((L.transition σ θ 0).symm q).1 = q.1 := by
  rw [← L.transition_fst σ θ,(L.transition σ θ 0).apply_symm_apply]

/-- The transition `z = Z(y)` from graph to angular coordinates on the face of level c. -/
def planar (c : ℝ) : R₂ ≃ₘ[ℝ] R₂ where
  toFun y := (L.transition σ θ 0 (c,y)).2
  invFun z := ((L.transition σ θ 0).symm (c,z)).2
  left_inv y := by
    have he : ((c,(L.transition σ θ 0 (c,y)).2) : FaceLabels) = L.transition σ θ 0 (c,y) :=
      Prod.ext (L.transition_fst σ θ (c,y)).symm rfl
    change ((L.transition σ θ 0).symm (c,(L.transition σ θ 0 (c,y)).2)).2 = y
    rw [he,(L.transition σ θ 0).symm_apply_apply]
  right_inv z := by
    have he : ((c,((L.transition σ θ 0).symm (c,z)).2) : FaceLabels) =
        (L.transition σ θ 0).symm (c,z) := Prod.ext (L.transition_symm_fst σ θ (c,z)).symm rfl
    change (L.transition σ θ 0 (c,((L.transition σ θ 0).symm (c,z)).2)).2 = z
    rw [he,(L.transition σ θ 0).apply_symm_apply]
  contMDiff_toFun := (contDiff_snd.comp ((L.transition σ θ 0).contDiff.comp
    (contDiff_prodMk_right c))).contMDiff
  contMDiff_invFun := (contDiff_snd.comp ((L.transition σ θ 0).symm.contDiff.comp
    (contDiff_prodMk_right c))).contMDiff

variable (c : ℝ)

/-- At every time the transition of the full charts restricts to `Z` on the face. -/
theorem transition_planar (ht : t ∈ Icc 0 S) (y : R₂) :
    L.transition σ θ t (c,y) = (c,L.planar σ θ c y) := by
  rw [L.transition_time σ θ ht]
  exact Prod.ext (L.transition_fst σ θ (c,y)) rfl

/-- The two charts label the same events. -/
theorem face_planar {p : ℝ × R₂} (hp : p.1 ∈ Icc 0 S) :
    (L.angularChart σ θ).face c (p.1,L.planar σ θ c p.2) = (L.graphChart σ θ).face c p := by
  refine Prod.ext rfl ?_
  change L.angular σ θ p.1 (c,L.planar σ θ c p.2) = L.graph σ θ p.1 (c,p.2)
  rw [← L.transition_planar σ θ c (zero_time T),L.angular_transition σ θ hp]

end LabelCharts

/-! ### Bounds of the transition -/

private theorem planar_deriv {Z : R₂ → R₂} {W : FaceLabels → FaceLabels} {c : ℝ}
    (hW : Differentiable ℝ W) (h : ∀ y, W (c,y) = (c,Z y)) (y w : R₂) :
    ‖join (fderiv ℝ W (c,y) (0,w))‖ = ‖fderiv ℝ Z y w‖ := by
  have h₁ := (hW (c,y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) c y)
  have he : W ∘ (fun y => (c,y)) = fun y => (c,Z y) := funext h
  rw [he] at h₁
  have h₂ := h₁.fst
  have h₃ := h₁.snd
  have hf : (fderiv ℝ W (c,y) (0,w)).1 = 0 :=
    DFunLike.congr_fun (h₂.unique (hasFDerivAt_const c y)) w
  have hs : (fderiv ℝ W (c,y) (0,w)).2 = fderiv ℝ Z y w :=
    (DFunLike.congr_fun h₃.fderiv w).symm
  have hn := join_norm (fderiv ℝ W (c,y) (0,w))
  rw [hf,hs,zero_pow two_ne_zero,zero_add] at hn
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hn

private theorem join_section (w : R₂) : ‖join ((0:ℝ),w)‖ = ‖w‖ := by
  have hn := join_norm ((0:ℝ),w)
  rw [zero_pow two_ne_zero,zero_add] at hn
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hn

namespace PrefixLabels

variable {h : UniformDatum T Λ} {o : T.slab.Oriented} {L : PrefixLabels h o} {D : ℝ}

namespace Comparison

variable (H : L.Comparison D) (σ : Sign) (θ : Sphere) (c : ℝ)
include H

theorem planar_bound (y w : R₂) : ‖fderiv ℝ (L.planar σ θ c) y w‖ ≤ D * ‖w‖ := by
  rw [← planar_deriv ((L.transition σ θ 0).contDiff.differentiable (by simp))
    (L.transition_planar σ θ c (zero_time T)) y w,← join_section w]
  exact H.transition σ θ 0 (zero_time T) _ _

theorem planar_symm_bound (z w : R₂) : ‖fderiv ℝ (L.planar σ θ c).symm z w‖ ≤ D * ‖w‖ := by
  have he (z : R₂) : (L.transition σ θ 0).symm (c,z) = (c,(L.planar σ θ c).symm z) :=
    Prod.ext (L.transition_symm_fst σ θ (c,z)) rfl
  rw [← planar_deriv ((L.transition σ θ 0).symm.contDiff.differentiable (by simp)) he z w,
    ← join_section w]
  exact H.transition_symm σ θ 0 (zero_time T) _ _

theorem planar_lower (y w : R₂) : D⁻¹ * ‖w‖ ≤ ‖fderiv ℝ (L.planar σ θ c) y w‖ := by
  let Z := L.planar σ θ c
  have h₁ := (Z.contDiff.differentiable (by simp) y).hasFDerivAt
  have h₂ := (Z.symm.contDiff.differentiable (by simp) (Z y)).hasFDerivAt.comp y h₁
  have he : ⇑Z.symm ∘ ⇑Z = id := funext Z.symm_apply_apply
  rw [he] at h₂
  have hw : fderiv ℝ Z.symm (Z y) (fderiv ℝ Z y w) = w :=
    DFunLike.congr_fun (h₂.unique (hasFDerivAt_id y)) w
  rw [inv_mul_le_iff₀ (zero_lt_one.trans_le H.one)]
  exact (congrArg norm hw).symm.trans_le (H.planar_symm_bound σ θ c _ _)

/-- `D⁻² ≤ |det DZ| ≤ D²`. -/
theorem planar_det (y : R₂) : (D^2)⁻¹ ≤ |(fderiv ℝ (L.planar σ θ c) y).det| ∧
    |(fderiv ℝ (L.planar σ θ c) y).det| ≤ D^2 := by
  have h0 := zero_lt_one.trans_le H.one
  rw [← inv_pow]
  exact euclidean_det_bounds (fderiv ℝ (L.planar σ θ c) y) (inv_pos.mpr h0)
    ((inv_le_one_of_one_le₀ H.one).trans H.one)
    fun v => ⟨H.planar_lower σ θ c y v,H.planar_bound σ θ c y v⟩

/-- The two norms of the time maxima over `[0,r]` are comparable with the factor `D`. -/
theorem maxNorm_comparison {r : ℝ} (h0 : 0 ≤ r) (hr : r ≤ S) {m : Event → ℝ}
    (hm : ContinuousOn m (faceSet T σ θ c r)) :
    ENNReal.ofReal D⁻¹ * (L.graphChart σ θ).maxNorm c r m ≤ (L.angularChart σ θ).maxNorm c r m ∧
      (L.angularChart σ θ).maxNorm c r m ≤
        ENNReal.ofReal D * (L.graphChart σ θ).maxNorm c r m := by
  have hD := zero_lt_one.trans_le H.one
  have hsq : 1 ≤ D^2 := one_le_pow₀ H.one
  have hb := chart_norms_continuous h0 hsq (L.planar σ θ c).toEquiv
    ((L.planar σ θ c).contDiff.of_le (by simp)) (fun y => (H.planar_det σ θ c y).1)
    (fun y => (H.planar_det σ θ c y).2) ((L.angularChart σ θ).magnitude_continuous hr hm) 2 ⊤
  have he : mixed r 2 ⊤ (fun p : ℝ × R₂ => m ((L.angularChart σ θ).face c
      (p.1,(L.planar σ θ c).toEquiv p.2))) = (L.graphChart σ θ).maxNorm c r m := by
    rw [(L.graphChart σ θ).maxNorm_eq h0 hr hm]
    refine congrArg (fun f => eLpNorm f 2 volume) (funext fun y => ?_)
    have hc (t : ℝ) (ht : t ∈ Icc 0 r) : m ((L.angularChart σ θ).face c
        (t,(L.planar σ θ c).toEquiv y)) = m ((L.graphChart σ θ).face c (t,y)) :=
      congrArg m (L.face_planar σ θ c (p := (t,y)) ⟨ht.1,ht.2.trans hr⟩)
    exact (rayTime_sup h0 ((L.angularChart σ θ).ray_continuous hr hm _)).trans
      ((iSup_congr fun t => iSup_congr fun ht => congrArg enorm (hc t ht)).trans
        (rayTime_sup h0 ((L.graphChart σ θ).ray_continuous hr hm y)).symm)
  have hp : (1 / (2:ℝ≥0∞)).toReal = 1/2 := by norm_num
  have h₁ : (D^2) ^ (1/2:ℝ) = D := by rw [← Real.sqrt_eq_rpow,Real.sqrt_sq hD.le]
  have h₂ : (D^2) ^ (-(1/2:ℝ)) = D⁻¹ := by rw [Real.rpow_neg (sq_nonneg D),h₁]
  rw [he,hp,h₁,h₂,← (L.angularChart σ θ).maxNorm_eq h0 hr hm] at hb
  have hi : ENNReal.ofReal D⁻¹ * ENNReal.ofReal D = 1 := by
    rw [← ENNReal.ofReal_mul (inv_pos.mpr hD).le,inv_mul_cancel₀ hD.ne',ENNReal.ofReal_one]
  refine ⟨(mul_le_mul_right hb.2 _).trans_eq ?_,?_⟩
  · rw [← mul_assoc,hi,one_mul]
  · calc
      _ = ENNReal.ofReal D * (ENNReal.ofReal D⁻¹ * (L.angularChart σ θ).maxNorm c r m) := by
        rw [← mul_assoc,mul_comm (ENNReal.ofReal D),hi,one_mul]
      _ ≤ _ := mul_le_mul_right hb.1 _

end Comparison

variable (L)

/-- **Lemma** `st:fe152-1:transition`, the comparison `D⁻¹S_g(F) ≤ S_a(F) ≤ DS_g(F)` for a field
with a magnitude continuous on the face. -/
theorem max_comparison (H : L.Comparison D) (σ : Sign) (θ : Sphere) (c : ℝ) {m : Event → ℝ}
    (hm : ContinuousOn m (faceSet T σ θ c S)) :
    ENNReal.ofReal D⁻¹ * L.graphMax σ θ c m ≤ L.angularMax σ θ c m ∧
      L.angularMax σ θ c m ≤ ENNReal.ofReal D * L.graphMax σ θ c m :=
  H.maxNorm_comparison σ θ c T.pos.le le_rfl hm

end PrefixLabels

/-- The two labels give the same supremum over the rays of the norms in `L^q(dt)`, also on shorter
intervals. -/
theorem LabelCharts.ray_supremum {h : UniformDatum T Λ} (L : LabelCharts h) (σ : Sign) (θ : Sphere)
    (c : ℝ) {r : ℝ} (hr : r ≤ S) (q : ℝ≥0∞) (m : Event → ℝ) :
    ⨆ y : R₂, eLpNorm (fun t => m ((L.graphChart σ θ).face c (t,y))) q
        (volume.restrict (Icc 0 r)) =
      ⨆ z : R₂, eLpNorm (fun t => m ((L.angularChart σ θ).face c (t,z))) q
        (volume.restrict (Icc 0 r)) := by
  rw [← (L.planar σ θ c).toEquiv.iSup_comp (g := fun z => eLpNorm
    (fun t => m ((L.angularChart σ θ).face c (t,z))) q (volume.restrict (Icc 0 r)))]
  refine iSup_congr fun y => eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact congrArg m (L.face_planar σ θ c (p := (t,y)) ⟨ht.1,ht.2.trans hr⟩).symm

end Curvature.Strategy.Provisional
