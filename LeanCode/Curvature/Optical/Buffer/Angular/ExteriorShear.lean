import Curvature.Exterior.LapseSize.Annulus
import Curvature.Optical.Buffer.Angular.ShearIncrement
import Curvature.Optical.Buffer.FaceCompare
import Curvature.Optical.Buffer.RayMeasure

/-!
# The exterior second form on a fixed target, `st:fd115-1:exterior-shear`

On an annulus put `ρ = R^{-3/2}E_R`. The exterior input bounds `∂g`, `k` and `∂m` by `Cρ`, and the
arc formula bounds the increments of `b`, `m` and `∂m`. Hence `χ = -(bH+k)(Π,Π)` is at most `Mρ` and
its increments are at most `(π/2)M|ω-ν|ρ`. The part of a section in the annulus has area at most
`256ΛR²`, and `Σ_R ρ²R² ≤ Σ_R E_R² ≤ (C_eη)²`.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ContDiff ENNReal Manifold Topology RealInnerProductSpace Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form christoffel)
open Dispersive (angularD)
open Exterior (radius enlargedEnvelope annulus)
open NormalData (momentum)
open PhaseSlab (length₁ planeBasis)
open Sobolev (axis)

namespace PreparedBuffer

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {P : Preparation p} {S h η I₀ : ℝ}
    (D : PreparedBuffer P S h η I₀) {C : ℝ} {Cg : ℕ → ℝ} {Cu : ℕ → ℕ → ℝ}

/-- `ρ = R^{-3/2}E_R`. -/
def annulusRate (j : ℕ) : ℝ := radius j ^ (-(3/2:ℝ)) * enlargedEnvelope η D.e j

theorem annulusRate_nonneg (j : ℕ) : 0 ≤ D.annulusRate j :=
  mul_nonneg (Real.rpow_nonneg (Exterior.radius_pos j).le _) (D.envelope_nonneg j)

section Annulus

variable (H : D.ExteriorJets C Cg Cu) (hC : 0 < C) {j : ℕ} (hj : P.R ≤ radius j) {t : ℝ}
    (ht : t ∈ Icc 0 S) {x : Space} (hx : x ∈ annulus (radius j))
include H hC hj ht hx

omit hC in
theorem coefficient_rates : ‖christoffel (fun y => D.slab.slice (t,y)) x‖ ≤
      3/2 * P.par.Λ * (C * D.annulusRate j) ∧ ‖D.slab.k (t,x)‖ ≤ C * D.annulusRate j := by
  have hΛ := D.Λ_pos
  have h := H.coefficient_le j hj t ht x hx
  rw [mul_assoc] at h
  have hg : DifferentiableAt ℝ (fun y => D.slab.slice (t,y)) x :=
    (D.slice_smooth.spatial ht).differentiable (by simp) x
  have h₁ := fderiv_form_le hg
  have h₂ := form_le_matrix (D.slab.k (t,x))
  have n₁ : 0 ≤ cartesianPartials 1 (fun y => coefMatrix (D.slab.slice (t,y))) x :=
    Real.sqrt_nonneg _
  have n₂ := norm_nonneg (coefMatrix (D.slab.k (t,x)))
  have hi : (D.slab.slice (t,x)).IsInvertible := by
    have h := RicciCoordinates.form_invertible (D.coef_definite ht x).det_pos.ne'
    rwa [form_eq] at h
  refine ⟨(christoffel_norm hΛ hi (D.lower t ht x)).trans (mul_le_mul_of_nonneg_left
    (h₁.trans ((le_add_of_nonneg_right n₂).trans h)) (by positivity)),
    h₂.trans ((le_add_of_nonneg_left n₁).trans h)⟩

theorem momentum_rates (θ : Sphere) : ‖momentum D.u t x θ‖ ≤ C ∧
    ‖angularD (momentum D.u t x) θ‖ ≤ C ∧
    ‖fderiv ℝ (fun y => momentum D.u t y θ) x‖ ≤ C * D.annulusRate j ∧
    ∀ i, ‖angularD (fun ν => fderiv ℝ (fun y => momentum D.u t y ν) x (axis i)) θ‖ ≤
      C * D.annulusRate j := by
  have hE := D.envelope_nonneg j
  have h₁ := H.momentum_le j hj t ht x hx θ
  have h₂ := H.gradient_le j hj t ht x hx θ
  have h₃ : C * radius j ^ (-(5/2:ℝ)) * enlargedEnvelope η D.e j ≤ C * D.annulusRate j := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
      (Exterior.PhaseScales.one_le_radius j) (by norm_num)) hE) hC.le
  have n₁ := norm_nonneg (momentum D.u t x θ)
  have n₂ := PhaseSlab.length₁_nonneg (innerSL ℝ) (angularD (momentum D.u t x) θ)
  have n₃ : 0 ≤ cartesianPartials 1 (fun y => momentum D.u t y θ) x := Real.sqrt_nonneg _
  have h₄ := h₂.trans h₃
  refine ⟨by linarith,(angular_le_length PhaseSlab.euclid_sq _).trans (by linarith),
    (fderiv_le_partials _ x).trans ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans h₄),
    fun i => ?_⟩
  refine (angular_le_length PhaseSlab.euclid_sq _).trans
    (le_trans ?_ ((le_add_of_nonneg_left n₃).trans h₄))
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => length₁ (innerSL ℝ)
    (angularD (fun ν => fderiv ℝ (fun y => momentum D.u t y ν) x (axis i)) θ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- The increments of `b`, `m` and `∂_xm`. -/
theorem momentum_increments (θ ν : Sphere) :
    |D.b (t,x) θ - D.b (t,x) ν| ≤ π/2 * ‖θ.val - ν.val‖ ∧
    ‖momentum D.u t x θ - momentum D.u t x ν‖ ≤ C * (π/2 * ‖θ.val - ν.val‖) ∧
    ‖fderiv ℝ (fun y => momentum D.u t y θ) x - fderiv ℝ (fun y => momentum D.u t y ν) x‖ ≤
      2 * (C * D.annulusRate j * (π/2 * ‖θ.val - ν.val‖)) := by
  have hr := D.annulusRate_nonneg j
  refine ⟨?_,?_,?_⟩
  · have h := sphere_increment (f := fun ν => D.b (t,x) ν) (fun w => D.lapse_angle_smooth ht w)
      zero_le_one (fun w => (angular_le_length PhaseSlab.scalar_sq _).trans
        (D.lapse_near ht w).2) θ ν
    rwa [one_mul] at h
  · refine sphere_increment (f := momentum D.u t x) (fun w => ?_) hC.le
      (fun w => (D.momentum_rates H hC hj ht hx w).2.1) θ ν
    rw [D.momentum_split]
    exact (D.flat_momentum_smooth ht (x := x) w).add (PhaseSlab.position_smooth w)
  · have hF : ContDiffOn ℝ ∞ (Initial.Cap.Outer.lift (Exterior.Phase.momentum D.flat t))
        ((univ : Set Space) ×ˢ ({0} : Set Space)ᶜ) :=
      Exterior.RoundJets.lift_smooth (Exterior.Phase.smooth_momentum D.flat ht).contMDiffOn
    have he (w : Sphere) : fderiv ℝ (fun y => momentum D.u t y w) x =
        fderiv ℝ (fun y => Exterior.Phase.momentum D.flat t (y,w)) x := by
      have h₁ : (fun y => momentum D.u t y w) = fun y => Exterior.Phase.momentum D.flat t (y,w) +
          w.val := funext fun y => congrFun (D.momentum_split t y) w
      rw [h₁,fderiv_add_const]
    set K := C * D.annulusRate j * (π/2 * ‖θ.val - ν.val‖) with hK
    have hK₀ : 0 ≤ K := by positivity
    refine (opNorm_le_columns (EuclideanSpace.basisFun (Fin 3) ℝ) _).trans
      (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    refine (Finset.sum_le_sum fun i _ => (?_ : _ ≤ K ^ 2)).trans ?_
    · refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [EuclideanSpace.basisFun_apply,sub_apply]
      refine sphere_increment (f := fun w => fderiv ℝ (fun y => momentum D.u t y w) x (axis i))
        ?_ (mul_nonneg hC.le hr) (fun w => (D.momentum_rates H hC hj ht hx w).2.2.2 i) θ ν
      simp only [he]
      exact partial_smooth hF x (axis i)
    · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      nlinarith [sq_nonneg K]

theorem hess_rates (θ ν : Sphere) :
    ‖spatialHess D.phase θ (t,x)‖ ≤ (C + 3/2 * P.par.Λ * C ^ 2) * D.annulusRate j ∧
    ‖spatialHess D.phase θ (t,x) - spatialHess D.phase ν (t,x)‖ ≤
      (2 * C + 3/2 * P.par.Λ * C ^ 2) * D.annulusRate j * (π/2 * ‖θ.val - ν.val‖) := by
  obtain ⟨g₁,-⟩ := D.coefficient_rates H hj ht hx
  obtain ⟨m₁,-,m₃,-⟩ := D.momentum_rates H hC hj ht hx θ
  obtain ⟨-,i₂,i₃⟩ := D.momentum_increments H hC hj ht hx θ ν
  have hΛ := D.Λ_pos
  have hr := D.annulusRate_nonneg j
  constructor
  · refine (hessForm_norm _ _ _).trans ((add_le_add m₃ (mul_le_mul m₁ g₁
      (ContinuousLinearMap.opNorm_nonneg _) hC.le)).trans_eq ?_)
    ring
  · have e : spatialHess D.phase θ (t,x) - spatialHess D.phase ν (t,x) = _ := hessForm_sub _ _ _ _ _
    rw [e]
    refine (hessForm_norm _ _ _).trans ((add_le_add i₃ (mul_le_mul i₂ g₁
      (ContinuousLinearMap.opNorm_nonneg _) (by positivity))).trans_eq ?_)
    ring

/-- The bounds for `A = bH+k` and its increments. -/
theorem shearForm_rates (θ ν : Sphere) :
    ‖D.shearForm θ (t,x)‖ ≤ (3 * C + 3 * P.par.Λ * C ^ 2) * D.annulusRate j ∧
    ‖D.shearForm θ (t,x) - D.shearForm ν (t,x)‖ ≤
      (5 * C + 9/2 * P.par.Λ * C ^ 2) * D.annulusRate j * (π/2 * ‖θ.val - ν.val‖) := by
  obtain ⟨-,g₂⟩ := D.coefficient_rates H hj ht hx
  obtain ⟨a₁,a₂⟩ := D.hess_rates H hC hj ht hx θ ν
  obtain ⟨b₁,-⟩ := D.hess_rates H hC hj ht hx ν ν
  obtain ⟨i₁,-,-⟩ := D.momentum_increments H hC hj ht hx θ ν
  have hb := (D.lapse_near ht (x := x) θ).1
  have hb' : ‖D.b (t,x) θ‖ ≤ 2 := by
    rw [Real.norm_of_nonneg (by linarith [hb.1])]
    exact hb.2
  have hΛ := D.Λ_pos
  have hr := D.annulusRate_nonneg j
  constructor
  · refine (norm_add_le _ _).trans ((add_le_add ((norm_smul_le _ _).trans
      (mul_le_mul hb' a₁ (norm_nonneg _) zero_le_two)) g₂).trans_eq ?_)
    ring
  · have e : D.shearForm θ (t,x) - D.shearForm ν (t,x) =
        D.b (t,x) θ • (spatialHess D.phase θ (t,x) - spatialHess D.phase ν (t,x)) +
          (D.b (t,x) θ - D.b (t,x) ν) • spatialHess D.phase ν (t,x) := by
      rw [BufferSlab.shearForm,BufferSlab.shearForm]
      module
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_smul_le _ _).trans
      (mul_le_mul hb' a₂ (norm_nonneg _) zero_le_two)) ((norm_smul_le _ _).trans
        (mul_le_mul i₁ b₁ (norm_nonneg _) (by positivity)))).trans_eq ?_)
    ring

/-- `|χ_ω| ≤ Mρ` and `|χ_ω-χ_ν| ≤ (π/2)M|ω-ν|ρ` on the annulus. -/
theorem annulus_shear (θ ν : Sphere) :
    PhaseSlab.size D.slab (t,x) (two (D.phase.jet (t,x) θ).chi) ≤
      3 * (P.par.Λ * (29 * C + 29 * P.par.Λ * C ^ 2)) * D.annulusRate j ∧
    PhaseSlab.size D.slab (t,x) (two ((D.phase.jet (t,x) θ).chi - (D.phase.jet (t,x) ν).chi)) ≤
      π/2 * (3 * (P.par.Λ * (29 * C + 29 * P.par.Λ * C ^ 2)) * ‖θ.val - ν.val‖ *
        D.annulusRate j) := by
  obtain ⟨a₁,a₂⟩ := D.shearForm_rates H hC hj ht hx θ ν
  obtain ⟨b₁,-⟩ := D.shearForm_rates H hC hj ht hx ν ν
  have hΛ := D.Λ_pos
  have hr := D.annulusRate_nonneg j
  have hq := chi_time (D := D.slab) (p := (t,x)) ht D.phase
  have hl (i : Fin 3) : D.slab.length (t,x) (D.frame.E i (t,x)) = 1 := D.frame.length_one ht i
  set d := ‖θ.val - ν.val‖ with hd
  have hd₀ : 0 ≤ d := norm_nonneg _
  have hπ : 1 ≤ π/2 := by linarith [Real.pi_gt_three]
  set r := D.annulusRate j with hr'
  constructor
  · refine (D.frame.size_two_le (p := (t,x)) ht (hq θ).1 (hq θ).2
      (K := P.par.Λ * (29 * C + 29 * P.par.Λ * C ^ 2) * r) (by positivity)
        fun i k => ?_).trans_eq (by ring)
    refine (D.chi_value ht x θ _ _).trans ?_
    rw [hl,hl,mul_one,mul_one,mul_assoc]
    refine mul_le_mul_of_nonneg_left (a₁.trans (mul_le_mul_of_nonneg_right ?_ hr)) hΛ.le
    nlinarith [mul_pos hΛ (sq_pos_of_pos hC)]
  · refine (D.frame.size_two_le (p := (t,x)) ht (A := (D.phase.jet (t,x) θ).chi -
      (D.phase.jet (t,x) ν).chi) (by rw [sub_apply,(hq θ).1,(hq ν).1,sub_zero])
        (fun X => by rw [sub_apply,sub_apply,(hq θ).2,(hq ν).2,sub_zero])
          (K := P.par.Λ * (29 * C + 29 * P.par.Λ * C ^ 2) * r * (π/2 * d)) (by positivity)
            fun i k => ?_).trans_eq (by ring)
    refine (D.chi_increment ht x θ ν D.charts _ _).trans ?_
    rw [hl,hl,mul_one,mul_one]
    refine (mul_le_mul_of_nonneg_left ?_ hΛ.le).trans_eq
      (b := P.par.Λ * ((29 * C + 29 * P.par.Λ * C ^ 2) * r * (π/2 * d))) (by ring)
    have h₁ : 8 * d * ‖D.shearForm ν (t,x)‖ ≤
        8 * (π/2 * d) * ((3 * C + 3 * P.par.Λ * C ^ 2) * r) :=
      mul_le_mul (by nlinarith) b₁ (norm_nonneg _) (by positivity)
    refine (add_le_add a₂ h₁).trans ?_
    have h₂ : 0 ≤ r * (π/2 * d) := by positivity
    have h₃ := mul_pos hΛ (sq_pos_of_pos hC)
    have h₄ : 0 ≤ (3/2 * (P.par.Λ * C ^ 2)) * (r * (π/2 * d)) := by positivity
    calc _ = (29 * C + (9/2 + 24) * (P.par.Λ * C ^ 2)) * (r * (π/2 * d)) := by ring
      _ ≤ (29 * C + 29 * (P.par.Λ * C ^ 2)) * (r * (π/2 * d)) :=
          mul_le_mul_of_nonneg_right (by linarith) h₂
      _ = _ := by ring

end Annulus

/-- The envelope part of the section estimate: `Σ_R (aρR)² ≤ (aC_eη)²`. -/
theorem envelope_total {a : ℝ} : ∑' j : ℕ, ENNReal.ofReal ((a * (D.annulusRate j * radius j)) ^ 2) ≤
    ENNReal.ofReal ((a * ((P.par.K + √2) * η)) ^ 2) := by
  have hK := zero_le_one.trans P.par.size
  have hη := D.η_mem
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₁ (j : ℕ) : (a * (D.annulusRate j * radius j)) ^ 2 ≤
      a ^ 2 * enlargedEnvelope η D.e j ^ 2 := by
    have hR := Exterior.radius_pos j
    have hE := D.envelope_nonneg j
    have h₂ : radius j ^ (-(3/2:ℝ)) * radius j ≤ 1 := by
      rw [← Real.rpow_add_one hR.ne']
      exact radius_rpow_le_one j (by norm_num)
    have h₃ : D.annulusRate j * radius j ≤ enlargedEnvelope η D.e j := by
      calc _ = radius j ^ (-(3/2:ℝ)) * radius j * enlargedEnvelope η D.e j := by
            rw [annulusRate]
            ring
        _ ≤ 1 * enlargedEnvelope η D.e j := mul_le_mul_of_nonneg_right h₂ hE
        _ = _ := one_mul _
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (D.annulusRate_nonneg j) hR.le) h₃ 2) (sq_nonneg a)
  refine (Finset.sum_le_sum fun j _ => h₁ j).trans ?_
  rw [← Finset.mul_sum,mul_pow]
  refine mul_le_mul_of_nonneg_left ((Exterior.envelope_sum_le hK hη.1 D.exterior.square N).trans
    (pow_le_pow_left₀ (add_nonneg (mul_nonneg hK hη.1) (by positivity)) ?_ 2)) (sq_nonneg a)
  have h₂ : η ^ 2 ≤ η := by nlinarith [hη.1,hη.2]
  nlinarith [mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg 2)]

/-- A field which vanishes on the output ball and is at most `aρ` on the exterior annuli has section
norms at most `16√Λ aC_eη`. -/
theorem annuli_norm {F : ℝ × Space → ℝ} {a : ℝ} (ha : 0 ≤ a) {t : ℝ} (ht : t ∈ Icc 0 S)
    (h₀ : ∀ x : Space, ‖x‖ ≤ P.R → F (t,x) ≤ 0)
    (h₁ : ∀ j, P.R ≤ radius j → ∀ x ∈ annulus (radius j), F (t,x) ≤ a * D.annulusRate j)
    (f : Face) :
    eLpNorm (fun x => ENNReal.ofReal (F (t,x))) 2 (f.area D.toBufferSlab t) ≤
      ENNReal.ofReal (16 * √P.par.Λ * a * ((P.par.K + √2) * η)) := by
  have hΛ := D.Λ_pos
  have hK := zero_le_one.trans P.par.size
  have hη : 0 ≤ η := D.η_mem.1
  have hm (j : ℕ) : MeasurableSet (annulus (radius j)) :=
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)).measurableSet
  set μ := f.area D.toBufferSlab t with hμ
  let G : ℕ → Space → ℝ≥0∞ := fun j => (annulus (radius j)).indicator fun _ =>
    ENNReal.ofReal (a * D.annulusRate j) ^ 2
  have h₂ (x : Space) : ENNReal.ofReal (F (t,x)) ^ 2 ≤ ∑' j, G j x := by
    by_cases hx : ‖x‖ ≤ P.R
    · rw [ENNReal.ofReal_of_nonpos (h₀ x hx)]
      simp
    · obtain ⟨j,hj,hx'⟩ := Exterior.LapseSize.dyadic_cover (j₀ := P.jR) (not_le.mp hx).le
      have hR : P.R ≤ radius j := pow_le_pow_right₀ one_le_two hj
      refine le_trans ?_ (ENNReal.le_tsum j)
      rw [show G j x = ENNReal.ofReal (a * D.annulusRate j) ^ 2 from indicator_of_mem hx' _]
      exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (h₁ j hR x hx')) 2
  have h₃ (j : ℕ) : ∫⁻ x, G j x ∂μ ≤
      ENNReal.ofReal ((16 * √P.par.Λ * a * (D.annulusRate j * radius j)) ^ 2) := by
    have hR := (Exterior.radius_pos j).le
    have hr := D.annulusRate_nonneg j
    refine (lintegral_indicator_const (hm j) _).trans_le ?_
    have h₄ : μ (annulus (radius j)) ≤ ENNReal.ofReal (64 * P.par.Λ * (2 * radius j) ^ 2) :=
      (measure_mono fun x hx => hx.2).trans (f.area_two D.charts ht (by positivity))
    refine (mul_le_mul_right h₄ _).trans_eq ?_
    rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h₅ := Real.sq_sqrt hΛ.le
    calc _ = 256 * P.par.Λ * a ^ 2 * (D.annulusRate j * radius j) ^ 2 := by ring
      _ = 256 * √P.par.Λ ^ 2 * a ^ 2 * (D.annulusRate j * radius j) ^ 2 := by rw [h₅]
      _ = _ := by ring
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
  have h₅ : 0 ≤ 16 * √P.par.Λ * a * ((P.par.K + √2) * η) := by positivity
  rw [lintegral_sq,← ENNReal.ofReal_pow h₅]
  refine (lintegral_mono h₂).trans ?_
  rw [lintegral_tsum fun j => (measurable_const.indicator (hm j)).aemeasurable]
  exact (ENNReal.tsum_le_tsum h₃).trans D.envelope_total

/-- Lemma `st:fd115-1:exterior-shear`. The constant M depends only on the exterior choices P, and
`C_e = K_e+√2` is the constant of the envelope. -/
theorem exterior_shear (P : Preparation p) : ∃ M : ℝ, 0 < M ∧
    ∀ {S h η I₀ : ℝ} (D : PreparedBuffer P S h η I₀),
      (∀ j, P.R ≤ radius j → ∀ t ∈ Icc 0 S, ∀ x ∈ annulus (radius j), ∀ θ : Sphere,
        PhaseSlab.size D.slab (t,x) (two (D.phase.jet (t,x) θ).chi) ≤
          M * radius j ^ (-(3/2:ℝ)) * enlargedEnvelope η D.e j) ∧
      ∀ θ ν : Sphere, D.faceSectionNorm θ (fun q => ENNReal.ofReal ((1 - P.ι q.2) *
        PhaseSlab.size D.slab q (two ((D.phase.jet q θ).chi - (D.phase.jet q ν).chi))))
          (Icc 0 S ×ˢ univ) ≤
            ENNReal.ofReal (16 * π * √P.par.Λ * (P.par.K + √2) * M * η * ‖(θ:Space) - ν‖) := by
  obtain ⟨C,Cg,Cu,hC,-,-,H⟩ := exterior_input P
  have hΛ : 0 < P.par.Λ := zero_lt_one.trans_le P.par.ellipticity
  set M := 3 * (P.par.Λ * (29 * C + 29 * P.par.Λ * C ^ 2)) with hM
  have hM₀ : 0 < M := by positivity
  refine ⟨M,hM₀,fun {S h η I₀} D => ⟨fun j hj t ht x hx θ => ?_,fun θ ν => ?_⟩⟩
  · rw [mul_assoc]
    exact (D.annulus_shear (H D) hC hj ht hx θ θ).1
  have hK := zero_le_one.trans P.par.size
  have hη : 0 ≤ η := D.η_mem.1
  set d := ‖(θ:Space) - ν‖ with hd
  have hd₀ : 0 ≤ d := norm_nonneg _
  obtain ⟨ι₁,ι₂,-,ι₃,-⟩ := P.ι_spec
  let F : ℝ × Space → ℝ := fun q => (1 - P.ι q.2) *
    PhaseSlab.size D.slab q (two ((D.phase.jet q θ).chi - (D.phase.jet q ν).chi))
  have hF : ContinuousOn F (Icc 0 S ×ˢ (univ : Set Space)) :=
    (continuous_const.sub (ι₁.continuous.comp continuous_snd)).continuousOn.mul
      (D.shear_size_continuous D.frame θ ν)
  refine (D.faceSectionNorm_le (F := fun q => ENNReal.ofReal (F q))
    (measurableSet_Icc.prod .univ) (fun q hq => hq)
      (ENNReal.continuous_ofReal.comp_continuousOn hF)
        (C := ENNReal.ofReal (16 * √P.par.Λ * (π/2 * (M * d)) * ((P.par.K + √2) * η)))
          fun v t ht => ?_).trans_eq ?_
  · have h₁ : (fun x : Space => (Icc 0 S ×ˢ (univ : Set Space)).indicator
        (fun q => ENNReal.ofReal (F q)) (t,x)) = fun x => ENNReal.ofReal (F (t,x)) :=
      funext fun x => indicator_of_mem (show (t,x) ∈ Icc 0 S ×ˢ (univ : Set Space) from
        ⟨ht,mem_univ _⟩) _
    rw [h₁]
    refine D.annuli_norm (F := F) (by positivity) ht (fun x hx => ?_) (fun j hj x hx => ?_)
      ⟨v,θ,planeBasis θ⟩
    · change (1 - P.ι x) * _ ≤ 0
      rw [ι₃ x hx,sub_self,zero_mul]
    · refine (mul_le_of_le_one_left (PhaseSlab.size_nonneg D.slab _)
        (by linarith [(ι₂ x).1])).trans ?_
      refine (D.annulus_shear (H D) hC hj ht hx θ ν).2.trans_eq ?_
      ring
  · rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 from (ENNReal.ofReal_ofNat 2).symm,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring

end PreparedBuffer
end Curvature.Optical.Buffer
