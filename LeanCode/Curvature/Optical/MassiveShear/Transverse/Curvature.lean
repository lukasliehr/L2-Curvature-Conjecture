import Curvature.Optical.CutTrace.Rotation
import Curvature.Optical.MassiveShear.Transverse.Source

/-!
# The curvature part of the radial commutator

For `st:fd116-2:transverse`. The curvature enters through `r_Z = b(β+β̲)/2`, whose components are of
size `η` in `H^{-1/2}`. The factor `J b/2` times the image of the section `U` under a fixed map has
a supremum and a differential in `L²` of size `η`. So the pairing with a compact test costs
`Cη²`, by duality and the multiplier theorem.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Manifold Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Angular (Sphere Space)
open CutTrace (Weak multiplierCost)
open Heat.Parameter (Time)
open Massive (W₂ block₂ clifford₂)
open Massive.Graph (graphCost)
open Sharp (X)
open Transverse (Sized Tests coefficient_section pairing_weak fderiv_le)

attribute [local instance] InnerProductSpace.complexToReal

/-- A real coefficient times the image of a section under a complex linear map. -/
theorem Transverse.coefficient_complex {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] {c : X → ℝ} {w : X → W} (R : W →L[ℂ] W) {A₀ A₁ B₀ B₁ : ℝ}
    (hc : ContDiff ℝ ∞ c) (hw : ContDiff ℝ ∞ w) (h₀ : ∀ y, |c y| ≤ A₀)
    (h₁ : eLpNorm (fderiv ℝ c) 2 volume ≤ ENNReal.ofReal A₁) (hA : 0 ≤ A₁)
    (k₀ : ∀ y, ‖w y‖ ≤ B₀) (k₁ : eLpNorm (fderiv ℝ w) 2 volume ≤ ENNReal.ofReal B₁)
    (hB : 0 ≤ B₁) : ContDiff ℝ ∞ (fun y => (c y : ℂ) • R (w y)) ∧
      (∀ y, ‖(c y : ℂ) • R (w y)‖ ≤ ‖R‖*(A₀*B₀)) ∧
        eLpNorm (fderiv ℝ fun y => (c y : ℂ) • R (w y)) 2 volume ≤
          ENNReal.ofReal (‖R‖*(A₀*B₁ + A₁*B₀)) := by
  have h := coefficient_section (R.restrictScalars ℝ) hc hw h₀ h₁ hA k₀ k₁ hB
  rw [ContinuousLinearMap.norm_restrictScalars] at h
  exact h

/-- The integral of a difference through the two integrals. -/
theorem Transverse.difference_integral {F G : X → ℂ} (hF : Integrable F) (hG : Integrable G)
    {a b : ℝ} (h₁ : ‖∫ y, F y‖ ≤ a) (h₂ : ‖∫ y, G y‖ ≤ b) :
    ‖∫ y, (-F y + G y)‖ ≤ a + b := by
  have h : ∫ y, (-F y + G y) = -(∫ y, F y) + ∫ y, G y := by
    rw [← integral_neg]
    exact integral_add hF.neg hG
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ h₂)
  rwa [norm_neg]

namespace Transverse

/-- The dimension of the space of values. -/
def rank (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] : ℝ := finrank ℂ W

/-- The pairing of a coefficient of order `-1/2` with a compact test in the graph norm. -/
theorem weak_pairing {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] {C₀ h η C : ℝ} {D : Massive.Block W}
    {P : Massive.Small C₀ h η} {M : Massive.Graph.Models D P C} {hd : D.Clifford}
    (hM : Massive.Graph.Conclusion M hd) {φ : X → W} {u : D.gradGraph P.toPlane}
    (hφ : Tests D P.toPlane φ u) {r : X → ℝ} {A B : ℝ} (hr : Weak (-(1/2)) r B) {a : X → W}
    (ha : ContDiff ℝ ∞ a) (hA : ∀ y, ‖a y‖ ≤ A)
    (h₂ : eLpNorm (fderiv ℝ a) 2 volume ≤ ENNReal.ofReal A) :
    ‖∫ y, (r y : ℂ) * ⟪a y,φ y⟫_ℂ‖ ≤
      rank W * (2 * (multiplierCost A * B * (graphCost C * ‖u‖))) := by
  have h₃ := pairing_weak (stdOrthonormalBasis ℂ W) hr ha hA h₂
    (hφ.component hM (stdOrthonormalBasis ℂ W))
  rwa [Fintype.card_fin] at h₃

theorem multiplierCost_mul (a b : ℝ) : multiplierCost (a*b) = multiplierCost a * b := by
  unfold multiplierCost
  ring

/-- The sum of the two bounds of the curvature pairing. -/
theorem curvature_algebra (n : ℝ) (m : Fin 2 → ℝ) (K A η g : ℝ) :
    n * (2 * (multiplierCost (6*K^2*m 0*A) * (2*(K*η)) * g)) +
      n * (2 * (multiplierCost (6*K^2*m 1*A) * (2*(K*η)) * g)) =
        (∑ i, n * (2 * (multiplierCost (6*K^2*m i) * (2*K)))) * A * η * g := by
  rw [Fin.sum_univ_two,multiplierCost_mul,multiplierCost_mul _ A]
  ring

end Transverse

open Transverse (coefficient_complex difference_integral rank weak_pairing curvature_algebra)

namespace Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (v : ℝ) (θ : Sphere) (t : Time S)

/-- The curvature component `(β+β̲)(e_j)` in the chart of a cut. -/
def curvatureEntry (j : Fin 2) (y : X) : ℝ :=
  D.phase.beta ((D.sheet v θ t).Φ y) θ ((D.sheet v θ t).E y j) +
    betaBar D.phase ((D.sheet v θ t).Φ y) θ ((D.sheet v θ t).E y j)

theorem curvatureEntry_weak (j : Fin 2) :
    Weak (-(1/2)) (D.curvatureEntry v θ t j) (2*(K*η)) := by
  have h : (D.face v θ).curvatureTrace ≤ ENNReal.ofReal (K*η) := (D.bounds v θ).curvatureTrace
  rw [Face.curvatureTrace] at h
  have h₁ : (D.face v θ).negativeOne (fun p => D.phase.beta p θ) ≤ ENNReal.ofReal (K*η) :=
    (le_add_self.trans le_self_add).trans h
  have h₂ : (D.face v θ).negativeOne (fun p => betaBar D.phase p θ) ≤ ENNReal.ofReal (K*η) :=
    le_add_self.trans h
  have key {a : ℝ × Space → (ℝ × Space) →L[ℝ] ℝ}
      (ha : D.phase.ScreenTensor θ fun p => AngularGeometry.one (a p))
      (hn : (D.face v θ).negativeOne a ≤ ENNReal.ofReal (K*η)) :
      Weak (-(1/2)) (fun y => a ((D.sheet v θ t).Φ y) ((D.sheet v θ t).E y j)) (K*η) := by
    refine Weak.of_size D.size_mul.1 ((D.sheet v θ t).entry_smooth ha ![j]).continuous ?_
    have e : (fun y => a ((D.sheet v θ t).Φ y) ((D.sheet v θ t).E y j)) =
        fun y => a ((D.face v θ).Φ (t.val,y)) ((D.face v θ).E (t.val,y) j) :=
      funext fun y => by rw [D.sheet_E,D.sheet_Φ]
    rw [e]
    refine (CutTrace.size_entry_le_listSize (-(1/2)) (fun i y =>
      a ((D.face v θ).Φ (t.val,y)) ((D.face v θ).E (t.val,y) i)) j).trans ?_
    exact (le_iSup₂ (f := fun (t : ℝ) (_ : t ∈ Icc 0 S) => CutTrace.listSize (-(1/2)) fun i y =>
      a ((D.face v θ).Φ (t,y)) ((D.face v θ).E (t,y) i)) t.val t.property).trans hn
  exact ((key (screen_tensor (beta_screen D.phase) (mem_univ θ)) h₁).add
    (key (screen_tensor (betaBar_screen D.phase) (mem_univ θ)) h₂)).mono (by linarith)

/-- The factor `J b/2` in the chart of a cut. -/
def curvatureWeight (y : X) : ℝ :=
  (D.cut v θ t).J y * (D.phase.b ((D.sheet v θ t).Φ y) θ / 2)

theorem curvatureWeight_bounds : ContDiff ℝ ∞ (D.curvatureWeight v θ t) ∧
    (∀ y, |D.curvatureWeight v θ t y| ≤ K) ∧
      eLpNorm (fderiv ℝ (D.curvatureWeight v θ t)) 2 volume ≤ ENNReal.ofReal (5*K^2*η) := by
  let R : ℝ →L[ℝ] ℝ := (1/2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hR : ‖R‖ = 1/2 := by
    rw [norm_smul,ContinuousLinearMap.norm_id,mul_one]
    norm_num
  have hK := D.K_pos
  have hη := D.size.1
  have hJ : eLpNorm (fderiv ℝ (D.cut v θ t).J) 2 volume ≤ ENNReal.ofReal (2*(K*η)) :=
    (eLpNorm_mono fun y => fderiv_le _ y).trans (D.plane v θ t).J_L2
  have hr (y : X) : |(D.cut v θ t).J y| ≤ 2 := by
    rw [abs_of_nonneg ((D.plane v θ t).J_pos y).le]
    exact ((D.plane v θ t).J_range y).2
  have hb (y : X) : ‖D.phase.b ((D.sheet v θ t).Φ y) θ‖ ≤ K := by
    rw [Real.norm_of_nonneg (D.lapse_le v θ t y).1]
    exact (D.lapse_le v θ t y).2
  obtain ⟨hs,hd⟩ := D.lapse_slope v θ t
  obtain ⟨h₁,h₂,h₃⟩ := coefficient_section R (D.plane v θ t).J_smooth hs hr hJ (by positivity) hb hd
    (by positivity)
  have e : (fun y => (D.cut v θ t).J y • R (D.phase.b ((D.sheet v θ t).Φ y) θ)) =
      D.curvatureWeight v θ t := by
    funext y
    change (D.cut v θ t).J y * (1/2 * D.phase.b ((D.sheet v θ t).Φ y) θ) = _
    rw [curvatureWeight]
    ring
  change ContDiff ℝ ∞ (fun y => (D.cut v θ t).J y • R (D.phase.b ((D.sheet v θ t).Φ y) θ)) at h₁
  change ∀ y, ‖(D.cut v θ t).J y • R (D.phase.b ((D.sheet v θ t).Φ y) θ)‖ ≤ _ at h₂
  change eLpNorm (fderiv ℝ fun y => (D.cut v θ t).J y • R (D.phase.b ((D.sheet v θ t).Φ y) θ)) 2
    volume ≤ _ at h₃
  rw [e] at h₁ h₃
  refine ⟨h₁,fun y => ?_,h₃.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have h := h₂ y
    rw [congrFun e y,Real.norm_eq_abs,hR] at h
    linarith
  · rw [hR]
    have h₄ : K*η ≤ K^2*η := by
      refine mul_le_mul_of_nonneg_right ?_ hη
      nlinarith [D.one]
    calc 1/2*(2*(4*(K*η)) + 2*(K*η)*K) = 4*(K*η) + K^2*η := by ring
      _ ≤ 5*K^2*η := by linarith

/-- The curvature part of the commutator tensor through the curvature components. -/
theorem curl_eq (y : X) :
    (D.cut v θ t).J y * (D.sheet v θ t).curl y 0 =
        -(D.curvatureEntry v θ t 1 y * D.curvatureWeight v θ t y) ∧
      (D.cut v θ t).J y * (D.sheet v θ t).curl y 1 =
        D.curvatureEntry v θ t 0 y * D.curvatureWeight v θ t y := by
  have h₀ : (D.sheet v θ t).curl y 0 =
      -rZ D.phase ((D.sheet v θ t).Φ y) θ ((D.sheet v θ t).E y 1) := if_pos rfl
  have h₁ : (D.sheet v θ t).curl y 1 =
      rZ D.phase ((D.sheet v θ t).Φ y) θ ((D.sheet v θ t).E y 0) := if_neg one_ne_zero
  rw [h₀,h₁,rZ_apply,rZ_apply,curvatureWeight,curvatureEntry,curvatureEntry]
  constructor <;> ring

/-- The fixed map in the entry `i` of the commutator. -/
def curlMap (i : Fin 2) : W₂ →L[ℂ] W₂ := (block₂.row i).comp block₂.S

/-- The constant of the pairing with the curvature. -/
def curvatureCost (K : ℝ) : ℝ :=
  ∑ i, rank W₂ * (2 * (multiplierCost (6*K^2*‖curlMap i‖) * (2*K)))

variable {D v θ t} in
/-- The pairing of the curvature part of the commutator with a compact test. -/
theorem curvature_integral {M : Massive.Graph.Models block₂ (D.plane v θ t) T.C}
    (hM : Massive.Graph.Conclusion M clifford₂) {w φ : X → W₂}
    {u : block₂.gradGraph (D.plane v θ t).toPlane}
    (hφ : Tests block₂ (D.plane v θ t).toPlane φ u) {A : ℝ}
    (hw : Transverse.Order block₂ (D.cut v θ t) w A) (hA : 0 ≤ A) (hs : ∀ y, ‖w y‖ ≤ A) :
    (∀ i, Continuous fun y => (((D.cut v θ t).J y * (D.sheet v θ t).curl y i : ℝ) : ℂ) *
      ⟪curlMap i (w y),φ y⟫_ℂ) ∧
    ‖∫ y, ∑ i, (((D.cut v θ t).J y * (D.sheet v θ t).curl y i : ℝ) : ℂ) *
      ⟪curlMap i (w y),φ y⟫_ℂ‖ ≤ curvatureCost K * A * η * (graphCost T.C * ‖u‖) := by
  have hK := D.K_pos
  have hη := D.size.1
  obtain ⟨c₁,c₂,c₃⟩ := D.curvatureWeight_bounds v θ t
  have hs' (i : Fin 2) := coefficient_complex (curlMap i) c₁ hw.smooth c₂ c₃ (by positivity) hs
    hw.deriv hA
  have h₀ (i : Fin 2) : 0 ≤ ‖curlMap i‖ := ContinuousLinearMap.opNorm_nonneg _
  have hm (i : Fin 2) : ‖curlMap i‖*(K*A + 5*K^2*η*A) ≤ 6*K^2*‖curlMap i‖*A := by
    have h₁ : K ≤ K^2 := by nlinarith [D.one]
    have h₂ : K^2*η ≤ K^2 := mul_le_of_le_one_right (sq_nonneg K) D.size.2
    have h₃ : K*A + 5*K^2*η*A ≤ 6*K^2*A := by nlinarith
    calc _ ≤ ‖curlMap i‖*(6*K^2*A) := mul_le_mul_of_nonneg_left h₃ (h₀ i)
      _ = _ := by ring
  have hn (i : Fin 2) : ‖curlMap i‖*(K*A) ≤ 6*K^2*‖curlMap i‖*A :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (h₀ i)).trans
      (hm i)
  have hr (j : Fin 2) := D.curvatureEntry_weak v θ t j
  have key (i j : Fin 2) := weak_pairing hM hφ (hr j) (hs' i).1
    (fun y => ((hs' i).2.1 y).trans (hn i))
      ((hs' i).2.2.trans (ENNReal.ofReal_le_ofReal (hm i)))
  have hc (i j : Fin 2) (y : X) : (D.curvatureEntry v θ t j y : ℂ) *
      ⟪(D.curvatureWeight v θ t y : ℂ) • curlMap i (w y),φ y⟫_ℂ =
        ((D.curvatureEntry v θ t j y * D.curvatureWeight v θ t y : ℝ) : ℂ) *
          ⟪curlMap i (w y),φ y⟫_ℂ := by
    have h : ⟪(D.curvatureWeight v θ t y : ℂ) • curlMap i (w y),φ y⟫_ℂ =
        (D.curvatureWeight v θ t y : ℂ) * ⟪curlMap i (w y),φ y⟫_ℂ :=
      (inner_smul_left (𝕜 := ℂ) (E := W₂) _ _ _).trans
        (congrArg (· * ⟪curlMap i (w y),φ y⟫_ℂ) (Complex.conj_ofReal _))
    rw [h]
    push_cast
    ring
  have e₀ (y : X) : (((D.cut v θ t).J y * (D.sheet v θ t).curl y 0 : ℝ) : ℂ) *
      ⟪curlMap 0 (w y),φ y⟫_ℂ = -((D.curvatureEntry v θ t 1 y : ℂ) *
        ⟪(D.curvatureWeight v θ t y : ℂ) • curlMap 0 (w y),φ y⟫_ℂ) := by
    rw [(D.curl_eq v θ t y).1,hc]
    push_cast
    ring
  have e₁ (y : X) : (((D.cut v θ t).J y * (D.sheet v θ t).curl y 1 : ℝ) : ℂ) *
      ⟪curlMap 1 (w y),φ y⟫_ℂ = (D.curvatureEntry v θ t 0 y : ℂ) *
        ⟪(D.curvatureWeight v θ t y : ℂ) • curlMap 1 (w y),φ y⟫_ℂ := by
    rw [(D.curl_eq v θ t y).2,hc]
  have hi (i j : Fin 2) : Continuous fun y => (D.curvatureEntry v θ t j y : ℂ) *
      ⟪(D.curvatureWeight v θ t y : ℂ) • curlMap i (w y),φ y⟫_ℂ :=
    (Complex.continuous_ofReal.comp (hr j).continuous).mul
      ((hs' i).1.continuous.inner hφ.smooth.continuous)
  have hj (i j : Fin 2) : Integrable fun y => (D.curvatureEntry v θ t j y : ℂ) *
      ⟪(D.curvatureWeight v θ t y : ℂ) • curlMap i (w y),φ y⟫_ℂ :=
    (hi i j).integrable_of_hasCompactSupport (.intro hφ.compact fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport hy,inner_zero_right,mul_zero])
  refine ⟨fun i => ?_,?_⟩
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simp only [e₀]
      exact (hi 0 1).neg
    · simp only [e₁]
      exact hi 1 0
  · have h₁ (y : X) : ∑ i, (((D.cut v θ t).J y * (D.sheet v θ t).curl y i : ℝ) : ℂ) *
        ⟪curlMap i (w y),φ y⟫_ℂ = -((D.curvatureEntry v θ t 1 y : ℂ) *
          ⟪(D.curvatureWeight v θ t y : ℂ) • curlMap 0 (w y),φ y⟫_ℂ) +
            (D.curvatureEntry v θ t 0 y : ℂ) *
              ⟪(D.curvatureWeight v θ t y : ℂ) • curlMap 1 (w y),φ y⟫_ℂ :=
      (Fin.sum_univ_two _).trans (congrArg₂ (· + ·) (e₀ y) (e₁ y))
    refine (congrArg norm (integral_congr_ae (.of_forall h₁))).le.trans
      ((difference_integral (hj 0 1) (hj 1 0) (key 0 1) (key 1 0)).trans_eq ?_)
    exact curvature_algebra (rank W₂) (fun i => ‖curlMap i‖) K A η _

end Prepared

end Curvature.Optical.MassiveShear
