import Curvature.ProductSlab.Impulse.CutPath
import Curvature.ProductSlab.Impulse.Data
import Curvature.ProductSlab.Impulse.StripLinear
import Curvature.ProductSlab.Impulse.TraceHessian

/-!
# Consequences of the impulse data

The conclusions of Definition `st:fm161-2:impulse-data`. Linearity of the distributional position
and uniqueness of representatives make `A(s)h = (Ph,TPh)(s)` and `Rh = □Ph` bounded linear maps on
the coefficient space, with continuous orbits of A. The comparison operators then give the inverses
`A(s)⁻¹` with the bound `2C_I'C_U` from the cap norms and strong continuity in s.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv Topology Matrix.Norms.L2Operator
open scoped Curvature.Sobolev.Homogeneous

noncomputable section

namespace Curvature.ProductSlab.Impulse

open Angular (Space)
open Restart.Completed (HomOne Graph)
open Strichartz (Coefficients)
open Wave.Normal

section Norms

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup X]
    [NormedSpace ℂ X]

theorem capOpNorm_nonneg (p : Seminorm ℂ E) (T : E →L[ℂ] X) : 0 ≤ capOpNorm p T :=
  Real.sInf_nonneg fun _ h => h.1

/-- The operator norm from an equivalent norm is attained as a bound. -/
theorem capOpNorm_le {p : Seminorm ℂ E} {M : ℝ} (hM : 1 ≤ M) (hp : CapNorm p M) (T : E →L[ℂ] X)
    (y : E) : ‖T y‖ ≤ capOpNorm p T * p y := by
  have hne : {c : ℝ | 0 ≤ c ∧ ∀ y, ‖T y‖ ≤ c * p y}.Nonempty := by
    refine ⟨‖T‖ * M,by positivity,fun y => (T.le_opNorm y).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hp.norm_le hM y) (norm_nonneg _)
  rcases (apply_nonneg p y).eq_or_lt with h0 | h0
  · obtain ⟨c,-,hc⟩ := hne
    have h := hc y
    rw [← h0,mul_zero] at h ⊢
    exact h
  · rw [← div_le_iff₀ h0]
    exact le_csInf hne fun c hc => (div_le_iff₀ h0).mpr (hc.2 y)

theorem capOpNorm_least {p : Seminorm ℂ E} {T : E →L[ℂ] X} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y, ‖T y‖ ≤ c * p y) : capOpNorm p T ≤ c :=
  csInf_le ⟨0,fun _ h => h.1⟩ ⟨hc,h⟩

end Norms

namespace Data

variable {S Λ : ℝ} {G : Slab S Λ} {η : Ioc (0:ℝ) 1} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X] (D : Data G η X)

/-- The position, the normal velocity and the residual solve the wave equation weakly. -/
theorem waveEquation (h : X) : WaveEquation G.toNormalMetric (graphPosition G.lt.le (D.path h))
    (graphVelocity G.lt.le (D.path h)) fun t => (D.source h t).value where
  time := by rw [← D.position,D.velocity]
  box := by rw [← D.position,D.residual]

/-- Sums of coefficients have the sums of the paths and of the residuals. -/
theorem linear_add (h k : X) :
    D.path (h + k) = D.path h + D.path k ∧ D.source (h + k) = D.source h + D.source k := by
  have hab := G.lt.le
  constructor
  · refine graph_ext G.toNormalMetric ?_ ?_
    · have H := Source.add (position_curve hab (D.path h)).source
        (position_curve hab (D.path k)).source
      rw [← D.position,D.P.map_add h k,D.position,D.position,← H.2]
      exact strip_congr_source H.1 (.of_forall fun t => position_add hab _ _ t)
    · have H := Source.add (lapse_curve G.toNormalMetric hab (D.path h)).source
        (lapse_curve G.toNormalMetric hab (D.path k)).source
      rw [← D.velocity,D.P.map_add h k,deriv_add,D.velocity,D.velocity]
      exact H.2.symm.trans (strip_congr_source H.1
        (.of_forall fun t => lapse_add G.toNormalMetric hab _ _ t))
  · refine source_ext ?_
    have H := Source.add (hom_source (D.source h)) (hom_source (D.source k))
    rw [← D.residual,D.P.map_add h k,box_add,D.residual,D.residual]
    exact H.2.symm.trans (strip_congr_source H.1 (source_add _ _))

/-- Multiples of coefficients have the multiples of the path and of the residual. -/
theorem linear_smul (c : ℂ) (h : X) :
    D.path (c • h) = c • D.path h ∧ D.source (c • h) = c • D.source h := by
  have hab := G.lt.le
  constructor
  · refine graph_ext G.toNormalMetric ?_ ?_
    · have H := Source.smul c (position_curve hab (D.path h)).source
      rw [← D.position,D.P.map_smul c h,D.position,← H.2]
      exact strip_congr_source H.1 (.of_forall fun t => position_smul hab _ c t)
    · have H := Source.smul c (lapse_curve G.toNormalMetric hab (D.path h)).source
      have K := strip_congr_source H.1
        (v := fun t x => G.n (t,x) • graphVelocity hab (c • D.path h) t x)
        (.of_forall (lapse_smul G.toNormalMetric hab (D.path h) c))
      have e : (∂_{direction (d := 3) 0} (D.P (c • h)) : 𝓓'(openStrip 0 S, ℂ)) =
          c • (∂_{direction (d := 3) 0} (D.P h) : 𝓓'(openStrip 0 S, ℂ)) :=
        (congrArg (fun T : 𝓓'(openStrip 0 S, ℂ) =>
          (∂_{direction (d := 3) 0} T : 𝓓'(openStrip 0 S, ℂ))) (D.P.map_smul c h)).trans
            (deriv_csmul _ c _)
      have e' := e.trans (congrArg (fun T : 𝓓'(openStrip 0 S, ℂ) => c • T) (D.velocity h))
      exact (D.velocity (c • h)).symm.trans (e'.trans (H.2.symm.trans K))
  · refine source_ext ?_
    have H := Source.smul c (hom_source (D.source h))
    rw [← D.residual,D.P.map_smul c h,box_csmul,D.residual]
    exact H.2.symm.trans (strip_congr_source H.1 (source_smul c _))

theorem path_norm_le (s : Icc (0:ℝ) S) (h : X) :
    ‖D.path h s‖ ≤ D.M * D.M_A * ‖h‖ := by
  rw [mul_assoc]
  exact ((D.cap_norm s).norm_le D.one_le_M _).trans
    (mul_le_mul_of_nonneg_left (D.path_le s h) (zero_le_one.trans D.one_le_M))

/-- The operator `A(s)h = (Ph,TPh)(s)`. -/
def A (s : Icc (0:ℝ) S) : X →L[ℂ] Graph η :=
  LinearMap.mkContinuous
    { toFun := fun h => D.path h s
      map_add' := fun h k => congrArg (fun z : C(Icc (0:ℝ) S, Graph η) => z s) (D.linear_add h k).1
      map_smul' := fun c h =>
        congrArg (fun z : C(Icc (0:ℝ) S, Graph η) => z s) (D.linear_smul c h).1 }
    (D.M * D.M_A) (D.path_norm_le s)

@[simp] theorem A_apply (s : Icc (0:ℝ) S) (h : X) : D.A s h = D.path h s := rfl

theorem A_zero : D.A ⟨0,le_rfl,G.lt.le⟩ = (D.A₀ : X →L[ℂ] Graph η) :=
  ContinuousLinearMap.ext D.initial

/-- The operators `A(s)` have the bound `M M_A` and continuous orbits. -/
theorem orbits : Orbits D.A (D.M * D.M_A) where
  bound _ := LinearMap.mkContinuous_norm_le _
    (mul_nonneg (zero_le_one.trans D.one_le_M) D.M_A_nonneg) _
  continuous h := (D.path h).continuous

theorem orbit_path (h : X) : D.orbits.orbit G.lt h = D.path h := rfl

theorem weight_le (h : X) : (spectralWeight (D.spectral h)).toReal ≤ ‖h‖ :=
  ENNReal.toReal_le_of_le_ofReal (norm_nonneg h) (D.dominated h)

theorem source_bound (h : X) : D.src (D.source h) ≤ D.C_R * η * ‖h‖ :=
  (D.source_le h).trans (mul_le_mul_of_nonneg_left (D.weight_le h)
    (mul_nonneg D.C_R_nonneg η.2.1.le))

/-- The residual `Rh = □Ph` as a bounded linear map into the source space. -/
def R : X →L[ℂ] HomForcing 0 S :=
  LinearMap.mkContinuous
    { toFun := D.source
      map_add' := fun h k => (D.linear_add h k).2
      map_smul' := fun c h => (D.linear_smul c h).2 }
    (D.Q * (D.C_R * η)) fun h => by
      rw [mul_assoc]
      exact (D.src_norm.norm_le D.one_le_Q _).trans
        (mul_le_mul_of_nonneg_left (D.source_bound h) (zero_le_one.trans D.one_le_Q))

theorem R_apply (h : X) : D.R h = D.source h := rfl

/-- The constant `C_I' = ‖A₀⁻¹‖_{0→X}`. -/
def C_I : ℝ := capOpNorm (D.cap ⟨0,le_rfl,G.lt.le⟩) (D.A₀.symm : Graph η →L[ℂ] X)

theorem C_I_nonneg : 0 ≤ D.C_I := capOpNorm_nonneg _ _

theorem C_I_le (y : Graph η) : ‖D.A₀.symm y‖ ≤ D.C_I * D.cap ⟨0,le_rfl,G.lt.le⟩ y :=
  capOpNorm_le D.one_le_M (D.cap_norm ⟨0,le_rfl,G.lt.le⟩) (D.A₀.symm : Graph η →L[ℂ] X) y

/-- The operators `A(s)` are invertible, with inverse bound `2C_I'C_U` from the cap norm and
strongly continuous inverses. -/
theorem inverse : (∀ s, (D.A s).IsInvertible) ∧
    (∀ s y, ‖(D.A s).inverse y‖ ≤ 2 * (D.C_I * D.C_U) * D.cap s y) ∧
    (∀ s, ‖(D.A s).inverse‖ ≤ 2 * D.M * D.C_I * D.C_U) ∧
    ∀ y, Continuous fun s => (D.A s).inverse y := by
  have hB : 0 ≤ D.C_I * D.C_U := mul_nonneg D.C_I_nonneg (zero_le_one.trans D.one_le_C_U)
  obtain ⟨h₁,h₂,h₃⟩ := cap_inverse D.cap D.one_le_M D.cap_norm hB D.A
    (fun h => (D.path h).continuous) D.B D.B_le D.B_close
  refine ⟨h₁,h₂,fun s => ?_,h₃⟩
  have hM := zero_le_one.trans D.one_le_M
  refine ContinuousLinearMap.opNorm_le_bound _ (by
    have := mul_nonneg hM hB
    nlinarith) fun y => (h₂ s y).trans ?_
  calc 2 * (D.C_I * D.C_U) * D.cap s y ≤ 2 * (D.C_I * D.C_U) * (D.M * ‖y‖) :=
        mul_le_mul_of_nonneg_left ((D.cap_norm s) y).2 (by positivity)
    _ = 2 * D.M * D.C_I * D.C_U * ‖y‖ := by ring

end Data

/-- The conclusions of Definition `st:fm161-2:impulse-data`: the comparison of the lapse norms and
the multiplier property at every time, the two forms of the wave operator on distributions, the
bounded linear maps `A(s)` and R with their equations, and the inverses. -/
theorem impulse_data {S Λ : ℝ} (G : Slab S Λ) {η : Ioc (0:ℝ) 1} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X] (D : Data G η X) :
    (lapseSlope G.n S ≤ ENNReal.ofReal Λ * G.slope ∧ Lapse G.n S) ∧
    (∀ v : 𝓓'(openStrip 0 S, ℂ), G.box strip_sub v = ∑ i, ∑ j,
      Restart.Completed.mulDist ((G.metricOn strip_sub).smooth_inverse i j)
        ((∂_{direction i} (∂_{direction j} v : 𝓓'(openStrip 0 S, ℂ)) : 𝓓'(openStrip 0 S, ℂ)) -
          ∑ k, Restart.Completed.mulDist
            ((G.metricOn strip_sub).smooth_symbol (by norm_num : 0 < 3) i k j)
            (∂_{direction k} v : 𝓓'(openStrip 0 S, ℂ)))) ∧
    (Orbits D.A (D.M * D.M_A) ∧ ∀ h, D.src (D.R h) ≤ D.C_R * η * ‖h‖ ∧
      WaveEquation G.toNormalMetric (graphPosition G.lt.le (D.orbits.orbit G.lt h))
        (graphVelocity G.lt.le (D.orbits.orbit G.lt h)) fun t => (D.R h t).value) ∧
    (∀ s, (D.A s).IsInvertible) ∧
    (∀ s y, ‖(D.A s).inverse y‖ ≤ 2 * (D.C_I * D.C_U) * D.cap s y) ∧
    (∀ s, ‖(D.A s).inverse‖ ≤ 2 * D.M * D.C_I * D.C_U) ∧
    ∀ y, Continuous fun s => (D.A s).inverse y :=
  ⟨⟨G.lapseSlope_le,G.lapse_mul⟩,fun v => (G.metricOn strip_sub).box_trace (by norm_num) v,
    ⟨D.orbits,fun h => ⟨D.source_bound h,D.waveEquation h⟩⟩,D.inverse⟩

end Curvature.ProductSlab.Impulse
