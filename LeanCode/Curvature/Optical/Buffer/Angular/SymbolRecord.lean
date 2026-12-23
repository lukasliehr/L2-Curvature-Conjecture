import Curvature.Optical.Buffer.Angular.RayRecord
import Curvature.Optical.Buffer.SymbolEstimates

/-!
# The symbol estimates of an angular cap

The second part of the conclusion of `st:a19-angular-symbol:global`. The own norms are the sums over
sections and faces at the same angle. For the cut weights the constant of `cut_weights` is chosen
for each power `a` before the power of `b-1`.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Manifold Real
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open Dispersive (angularD)
open Metric (closedBall)
open PhaseSlab (amplitude sectionArea)

/-- Bounds on all sections for a vector valued field. -/
theorem BufferSlab.secNorm_of_sections {S Λ : ℝ} {B : BufferSlab S Λ} {θ : Sphere} {V : Type*}
    [NormedAddCommGroup V] {f : ℝ × Space → V} {E : ℝ≥0∞} (h : ∀ t ∈ Icc 0 S, ∀ v,
      eLpNorm (fun x => f (t,x)) 2 (sectionArea B.phase t v θ) ≤ E) :
    B.secNorm 2 θ (fun q => ‖f q‖ₑ) ≤ E :=
  iSup₂_le fun t ht => iSup_le fun v => (eLpNorm_enorm _).trans_le (h t ht v)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p₀ : Initial.Annulus.Parameters A}

/-- The constant of the symbol estimates. -/
def recordConst (P : Preparation p₀) (K E : ℝ) : ℝ :=
  33*K + 17*E + 2*K*E + 1024*√P.par.Λ*radiusTwo 2 P.par.Λ P.R*K

/-- The constant for the weight with the power `a`. -/
def weightConstant (K E M a : ℝ) : ℝ := (PhaseSlab.cut_weights a (K + 2) (4*K + E + M)).choose

namespace AngularCap

variable {P : Preparation p₀} {F : CapChoices} {S h η I₀ cs : ℝ} {j : ℕ}
    {D : AngularCap P F S h η I₀ cs j} {K E M : ℝ} (H : D.toPreparedBuffer.PhysicalBounds K)
    (H' : D.toPreparedBuffer.IncrementBounds E)

include D in
theorem radiusTwo_nonneg : 0 ≤ radiusTwo 2 P.par.Λ P.R := by
  obtain ⟨-,h1,h2,-⟩ := D.input.radii_order
  have h3 := P.R_pos
  linarith

include H H' in
/-- The constant dominates the constants of the single estimates. -/
theorem recordConst_le : 0 ≤ K ∧ 0 ≤ E ∧ 33*K ≤ recordConst P K E ∧
    17*E + 2*K*E + 24*K ≤ recordConst P K E ∧
      1024*√P.par.Λ*radiusTwo 2 P.par.Λ P.R*K ≤ recordConst P K E := by
  have hK : 0 ≤ K := zero_le_one.trans H.one_le
  have hE : 0 ≤ E := zero_le_one.trans H'.one_le
  have h1 : 0 ≤ 1024*√P.par.Λ*radiusTwo 2 P.par.Λ P.R*K := by
    have h2 := radiusTwo_nonneg (D := D)
    positivity
  have h2 : 0 ≤ K*E := mul_nonneg hK hE
  unfold recordConst
  exact ⟨hK,hE,by linarith,by linarith,by linarith⟩

include D in
theorem const_mono {r : ℝ} (hr : r ≤ recordConst P K E) : r*η ≤ recordConst P K E * η :=
  mul_le_mul_of_nonneg_right hr D.η_pos.le

/-- The increment of the projected metric times `τ`, with a continuous majorant. -/
def metricMajorant (D : AngularCap P F S h η I₀ cs j) (θ ν : Sphere) (p : ℝ × Space) : ℝ :=
  6 * |PhaseSlab.tau D.phase p θ - PhaseSlab.tau D.phase p ν| +
    12 * ‖(θ:Space) - ν‖ * |PhaseSlab.tau D.phase p θ|

theorem metricMajorant_le (D : AngularCap P F S h η I₀ cs j) (θ ν : Sphere) {p : ℝ × Space}
    (hp : p.1 ∈ Icc 0 S) : |PhaseSlab.size D.slab p (two (PhaseSlab.tau D.phase p θ •
      D.screenMetric p θ - PhaseSlab.tau D.phase p ν • D.screenMetric p ν))| ≤
        |D.metricMajorant θ ν p| := by
  have h1 : D.slab.length p (D.N p θ - D.N p ν) ≤ 2 * ‖(θ:Space) - ν‖ :=
    D.charts.chord p.1 hp p.2 θ ν
  rw [abs_of_nonneg (PhaseSlab.size_nonneg _ _)]
  refine (D.tau_gamma_increment hp D.frame θ ν _ _).trans (le_trans ?_ (le_abs_self _))
  have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (PhaseSlab.tau D.phase p θ))
  unfold metricMajorant
  linarith

theorem metricMajorant_continuous (D : AngularCap P F S h η I₀ cs j) (θ ν : Sphere) :
    ContinuousOn (D.metricMajorant θ ν) (Icc 0 S ×ˢ (univ : Set Space)) :=
  (continuousOn_const.mul ((D.tau_smoothOn θ).continuousOn.sub
    (D.tau_smoothOn ν).continuousOn).abs).add
      (continuousOn_const.mul (D.tau_smoothOn θ).continuousOn.abs)

include H H' in
theorem metricMajorant_own {θ ν : Sphere} (hd : ‖(θ:Space) - ν‖ ≤ aperture P I₀) :
    D.SliceBound θ (D.metricMajorant θ ν) ((6*E + 12*K)*η*‖(θ:Space) - ν‖) := by
  obtain ⟨hK,hE,-⟩ := recordConst_le H H'
  have hη := D.η_pos.le
  refine ((((H'.tau θ ν hd).mono (f := fun p => |PhaseSlab.tau D.phase p θ -
      PhaseSlab.tau D.phase p ν|) (fun p _ => (abs_abs _).le) le_rfl).smul (a := 6)
        (by norm_num)).add (continuousOn_const.mul ((D.tau_smoothOn θ).continuousOn.sub
          (D.tau_smoothOn ν).continuousOn).abs) (continuousOn_const.mul
            (D.tau_smoothOn θ).continuousOn.abs) (((H.tau_own θ).mono
              (f := fun p => |PhaseSlab.tau D.phase p θ|) (fun p _ => (abs_abs _).le)
                le_rfl).smul (a := 12 * ‖(θ:Space) - ν‖) (by positivity))
                  (by positivity) (by positivity)).mono (fun _ _ => le_rfl) (le_of_eq (by ring))

/-- The symbol `G_a` is the cut scalar weight. -/
theorem weight_eq (a : ℝ) (q : ℕ) (p : ℝ × Space) (θ : Sphere) :
    D.Ga a q p θ = PhaseSlab.cutWeight D.toOpticalSlab P.ι a q p θ := by
  change D.b p θ ^ a * (P.ι p.2 * PhaseSlab.tau D.phase p θ * (D.b p θ - 1)^q) =
    P.ι p.2 * D.b p θ ^ a * PhaseSlab.tau D.phase p θ * (D.b p θ - 1)^q
  ring

theorem weight_scale (C : ℝ) (q : ℕ) : C * (η*(1/64)^q) = C * D.weight q := by
  rw [weight,one_div,inv_pow,div_eq_mul_inv]

/-- The estimate for the cut weights with the constant for the power `a`. -/
theorem weightConstant_spec (K E M a : ℝ) : 1 ≤ weightConstant K E M a ∧ ∀ {S : ℝ}
    (Q : PhaseSlab.OpticalSlab S Space) {Λ cF η : ℝ} {ι : Space → ℝ},
    PhaseSlab.CutInput Q Λ ι (K + 2) (4*K + E + M) cF η → ∀ n : ℕ,
    (∀ t ∈ Icc 0 S, ∀ x ν, |PhaseSlab.cutWeight Q ι a n (t,x) ν| ≤
      weightConstant K E M a * (η*(1/64)^n)) ∧
    (∀ (ν θ : Sphere) (δ : ℝ), ‖θ.val - ν.val‖ ≤ δ → δ ≤ cF →
      Q.ownNorm 2 θ (fun q => ‖PhaseSlab.cutWeight Q ι a n q θ -
          PhaseSlab.cutWeight Q ι a n q ν‖ₑ) +
        Q.secNorm 2 θ (fun q => ‖PhaseSlab.cutWeight Q ι a n q θ -
          PhaseSlab.cutWeight Q ι a n q ν‖ₑ) ≤
            ENNReal.ofReal (weightConstant K E M a * (η*(1/64)^n) * δ)) ∧
    ∀ θ, ∀ t ∈ Icc 0 S, ∀ v,
      eLpNorm (fun x => Q.gradLength (fun q => PhaseSlab.cutWeight Q ι a n q θ) (t,x)) 2
          (sectionArea Q.phase t v θ) ≤ ENNReal.ofReal (weightConstant K E M a * (η*(1/64)^n)) ∧
        eLpNorm (fun x => angularD (PhaseSlab.cutWeight Q ι a n (t,x)) θ) 2
          (sectionArea Q.phase t v θ) ≤
            ENNReal.ofReal (weightConstant K E M a * (η*(1/64)^n)) :=
  (PhaseSlab.cut_weights a (K + 2) (4*K + E + M)).choose_spec

section Fields

include H H'

theorem tau_star {ν θ : Sphere} {r : ℝ} (hr : r ≤ aperture P I₀) (hθ : ‖(θ:Space) - ν‖ ≤ r) :
    D.starNorm θ (fun q => ‖PhaseSlab.tau D.phase q θ - PhaseSlab.tau D.phase q ν‖ₑ) ≤
      ENNReal.ofReal (recordConst P K E * η * r) := by
  obtain ⟨hK,hE,h1,h2,h3⟩ := recordConst_le H H'
  have hη := D.η_pos.le
  have hn := norm_nonneg ((θ:Space) - ν)
  refine (H'.tau θ ν (hθ.trans hr)).star ((D.tau_smoothOn θ).continuousOn.sub
    (D.tau_smoothOn ν).continuousOn) (fun _ _ => le_rfl) ?_ (by positivity)
  refine le_trans (le_of_eq ?_) (mul_le_mul (const_mono (D := D) (r := 2*E) ?_) hθ hn
    (mul_nonneg (by linarith) hη))
  · ring
  · nlinarith [mul_nonneg hK hE]

theorem metric_star {ν θ : Sphere} {r : ℝ} (hr : r ≤ aperture P I₀) (hθ : ‖(θ:Space) - ν‖ ≤ r) :
    D.starNorm θ (fun q => ‖PhaseSlab.size D.slab q (two (PhaseSlab.tau D.phase q θ •
      D.screenMetric q θ - PhaseSlab.tau D.phase q ν • D.screenMetric q ν))‖ₑ) ≤
        ENNReal.ofReal (recordConst P K E * η * r) := by
  obtain ⟨hK,hE,h1,h2,h3⟩ := recordConst_le H H'
  have hη := D.η_pos.le
  have hn := norm_nonneg ((θ:Space) - ν)
  refine (metricMajorant_own H H' (hθ.trans hr)).star (D.metricMajorant_continuous θ ν)
    (fun p hp => D.metricMajorant_le θ ν hp) ?_ (by positivity)
  refine le_trans (le_of_eq ?_) (mul_le_mul (const_mono (D := D) (r := 12*E + 24*K) ?_) hθ hn
    (mul_nonneg (by linarith) hη))
  · ring
  · nlinarith [mul_nonneg hK hE]

theorem amplitude_star {ν θ : Sphere} {r : ℝ} (hr : r ≤ aperture P I₀)
    (hθ : ‖(θ:Space) - ν‖ ≤ r) : D.starNorm θ (fun q => ‖amplitude D.phase q θ -
      amplitude D.phase q ν‖ₑ) ≤ ENNReal.ofReal (recordConst P K E * η * r) := by
  obtain ⟨hK,hE,h1,h2,h3⟩ := recordConst_le H H'
  have hη := D.η_pos.le
  have hn := norm_nonneg ((θ:Space) - ν)
  refine (PreparedBuffer.amplitude_increment H H' (hθ.trans hr)).star
    ((D.amplitude_continuous θ).sub (D.amplitude_continuous ν)) (fun _ _ => le_rfl) ?_
      (by positivity)
  refine le_trans (le_of_eq ?_) (mul_le_mul (const_mono (D := D) (r := 4*E + 2*K*E) ?_) hθ hn
    (mul_nonneg (by linarith) hη))
  · ring
  · nlinarith [mul_nonneg hK hE]

theorem d_star {ν θ : Sphere} {r : ℝ} (hθ : ‖(θ:Space) - ν‖ ≤ r) :
    D.starNorm θ (fun q => ‖D.d q θ - D.d q ν‖ₑ) ≤
      ENNReal.ofReal (recordConst P K E * η * r) := by
  obtain ⟨hK,hE,h1,h2,h3⟩ := recordConst_le H H'
  have hη := D.η_pos.le
  have hn := norm_nonneg ((θ:Space) - ν)
  refine (H.scalar_increment θ ν).star (continuousOn_const.mul D.scalarMajorant_continuous)
    (fun p hp => D.scalar_increment_le θ ν hp) ?_ (by positivity)
  refine le_trans (le_of_eq ?_) (mul_le_mul (const_mono (D := D) (r := 20*K) ?_) hθ hn
    (mul_nonneg (by linarith) hη))
  · ring
  · linarith

omit H' in
theorem d_ray (ν : Sphere) (a : NormalizedPhase.AngularBasis ν) (v : ℝ) :
    D.Q a v (fun q => D.d q ν) ≤ ENNReal.ofReal (K*η) := by
  rw [Q,planar,eLpNorm_exponent_top]
  refine essSup_le_of_ae_le _ (.of_forall fun y => ?_)
  change ‖eLpNorm (fun t => D.d (t,D.chart a (t,(v,y))) ν) 2 (volume.restrict (Icc 0 S))‖ₑ ≤
    ENNReal.ofReal (K*η)
  rw [enorm_eq_self]
  refine le_trans (le_of_eq ?_) (H.rays ⟨v,ν,a⟩ 1 y)
  rw [timeSquare_eq,← eLpNorm_enorm]
  exact congrArg (fun g : ℝ → ℝ≥0∞ => eLpNorm g 2 (volume.restrict (Icc 0 S)))
    (funext fun t => Real.enorm_eq_ofReal_abs _)

theorem b_star (θ : Sphere) : D.secNorm 2 θ (D.outer.indicator fun q => ‖D.db q θ‖ₑ) ≤
    ENNReal.ofReal (recordConst P K E * η) := by
  obtain ⟨hK,hE,h1,h2,h3⟩ := recordConst_le H H'
  have hη := D.η_pos.le
  have h4 := BufferSlab.sliceBound_ball (θ := θ) D.charts (radiusTwo_nonneg (D := D))
    (c := 128*(K*η)) (by positivity) (f := D.outer.indicator fun p => ‖D.db p θ‖)
    (fun p hp => ?_) (fun p hp => indicator_of_notMem (fun h2 => ?_) _)
  · refine (PhaseSlab.OpticalSlab.secNorm_le fun t ht v => ?_).trans
      (ENNReal.ofReal_le_ofReal (const_mono (D := D) h3))
    refine (eLpNorm_mono_enorm fun x => ?_).trans ((h4 t ht v).trans_eq ?_)
    · rw [enorm_eq_self]
      by_cases hx : (t,x) ∈ D.outer
      · rw [indicator_of_mem hx,indicator_of_mem hx]
        exact (enorm_norm _).ge
      · rw [indicator_of_notMem hx]
        exact zero_le
    · congr 1
      ring
  · by_cases hx : p ∈ D.outer
    · rw [indicator_of_mem hx,abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)]
      refine (D.db_le hp θ).2.trans ?_
      have h5 := H.chart_le
      linarith
    · rw [indicator_of_notMem hx,abs_zero]
      positivity
  · have h5 : ‖p.2‖ ≤ radiusTwo 2 P.par.Λ P.R := by simpa using h2.2
    exact absurd hp (not_lt.mpr h5)

theorem amplitude_all : (⨆ p ∈ Icc 0 S ×ˢ (univ : Set Space), ⨆ θ, ‖amplitude D.phase p θ‖ₑ) +
    (⨆ θ, (D.ownNorm 2 θ (fun q => ‖amplitude D.phase q θ‖ₑ) +
      D.ownNorm 2 θ (fun q => ‖PhaseSlab.size D.slab q (one (D.dAmplitude q θ))‖ₑ))) ≤
        ENNReal.ofReal (recordConst P K E * η) := by
  obtain ⟨hK,hE,h1,h2,h3⟩ := recordConst_le H H'
  have hη := D.η_pos.le
  have h4 : (⨆ p ∈ Icc 0 S ×ˢ (univ : Set Space), ⨆ θ, ‖amplitude D.phase p θ‖ₑ) ≤
      ENNReal.ofReal (2*K*η) := iSup₂_le fun p hp => iSup_le fun θ => by
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (H.amplitude_sup hp.1 θ)
  have h5 : (⨆ θ, (D.ownNorm 2 θ (fun q => ‖amplitude D.phase q θ‖ₑ) +
      D.ownNorm 2 θ (fun q => ‖PhaseSlab.size D.slab q (one (D.dAmplitude q θ))‖ₑ))) ≤
        ENNReal.ofReal (2*K*η) + ENNReal.ofReal (K*η) := iSup_le fun θ => add_le_add
    ((H.amplitude_own θ).face (D.amplitude_continuous θ)).own (H.amplitude_diff θ).own
  refine (add_le_add h4 h5).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (const_mono (D := D) (r := 5*K) ?_))
  · ring
  · linarith

theorem metric_sup {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (ν : Sphere) : PhaseSlab.size D.slab p
    (two (PhaseSlab.tau D.phase p ν • D.screenMetric p ν)) ≤ recordConst P K E * η := by
  obtain ⟨hK,hE,h1,h2,h3⟩ := recordConst_le H H'
  have hη := D.η_pos.le
  have h4 : two (PhaseSlab.tau D.phase p ν • D.screenMetric p ν) =
      PhaseSlab.tau D.phase p ν • two (D.screenMetric p ν) := rfl
  rw [h4,PhaseSlab.size_smul]
  refine (mul_le_mul (H.tau_sup p hp ν) (D.gamma_size hp D.frame ν)
    (PhaseSlab.size_nonneg _ _) (by positivity)).trans (le_trans (le_of_eq ?_)
      (const_mono (D := D) (r := 6*K) (by linarith)))
  ring

theorem second_star (θ : Sphere) : D.starNorm θ (fun q => ‖PhaseSlab.size D.slab q
    (two (D.second q))‖ₑ) ≤ ENNReal.ofReal (recordConst P K E * η) := by
  obtain ⟨hK,hE,h1,h2,h3⟩ := recordConst_le H H'
  have hη := D.η_pos.le
  exact (H.second_own θ).star (D.second_length_continuous D.frame) (fun _ _ => le_rfl)
    (le_trans (le_of_eq (by ring)) (const_mono (D := D) (r := 2*K) (by linarith)))
      (by positivity)

theorem log_star (θ : Sphere) : D.starNorm θ (fun q => ‖D.gradLength D.logLapse q‖ₑ) ≤
    ENNReal.ofReal (recordConst P K E * η) := by
  obtain ⟨hK,hE,h1,h2,h3⟩ := recordConst_le H H'
  have hη := D.η_pos.le
  exact (H.accel θ).star (D.gradLength_continuous D.log_contDiff) (fun _ _ => le_rfl)
    (le_trans (le_of_eq (by ring)) (const_mono (D := D) (r := 2*K) (by linarith)))
      (by positivity)

theorem tau_turn (θ : Sphere) : D.secNorm 2 θ (fun q => ‖angularD (PhaseSlab.tau D.phase q) θ‖ₑ) ≤
    ENNReal.ofReal (recordConst P K E * η) := by
  obtain ⟨hK,hE,h1,h2,h3⟩ := recordConst_le H H'
  have h4 := ENNReal.ofReal_le_ofReal (const_mono (D := D) (r := K)
    (show K ≤ recordConst P K E by linarith))
  exact BufferSlab.secNorm_of_sections (f := fun p => angularD (PhaseSlab.tau D.phase p) θ)
    fun t ht v => (H.turn_sections θ ht v).trans h4

end Fields

section Weights

variable (hcut : PhaseSlab.CutInput D.toOpticalSlab P.par.Λ P.ι (K + 2) (4*K + E + M)
  (recordAngle P I₀) η) (a : ℝ) (q : ℕ)
include hcut

omit hcut in
theorem weight_fun : D.Ga a q = PhaseSlab.cutWeight D.toOpticalSlab P.ι a q :=
  funext fun p => funext fun θ => D.weight_eq a q p θ

theorem weight_sup {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (ν : Sphere) :
    |D.Ga a q p ν| ≤ weightConstant K E M a * D.weight q := by
  rw [weight_fun,← D.weight_scale]
  exact ((weightConstant_spec K E M a).2 _ hcut q).1 p.1 hp p.2 ν

theorem weight_star {ν θ : Sphere} {r : ℝ} (hr : r ≤ aperture P I₀) (hθ : ‖(θ:Space) - ν‖ ≤ r) :
    D.starNorm θ (fun p => ‖D.Ga a q p θ - D.Ga a q p ν‖ₑ) ≤
      ENNReal.ofReal (weightConstant K E M a * D.weight q * r) := by
  rw [weight_fun,← D.weight_scale]
  exact ((weightConstant_spec K E M a).2 _ hcut q).2.1 ν θ r hθ (hr.trans_eq D.recordAngle_eq.symm)

theorem weight_grad (θ : Sphere) : D.secNorm 2 θ (fun p =>
    ‖D.gradLength (fun p => D.Ga a q p θ) p‖ₑ) ≤
      ENNReal.ofReal (weightConstant K E M a * D.weight q) := by
  rw [weight_fun,← D.weight_scale]
  exact BufferSlab.secNorm_of_sections (f := fun p => D.toOpticalSlab.gradLength
    (fun p => PhaseSlab.cutWeight D.toOpticalSlab P.ι a q p θ) p) fun t ht v =>
      (((weightConstant_spec K E M a).2 _ hcut q).2.2 θ t ht v).1

theorem weight_turn (θ : Sphere) : D.secNorm 2 θ (fun p => ‖angularD (D.Ga a q p) θ‖ₑ) ≤
    ENNReal.ofReal (weightConstant K E M a * D.weight q) := by
  rw [weight_fun,← D.weight_scale]
  exact BufferSlab.secNorm_of_sections (f := fun p =>
    angularD (PhaseSlab.cutWeight D.toOpticalSlab P.ι a q p) θ) fun t ht v =>
      (((weightConstant_spec K E M a).2 _ hcut q).2.2 θ t ht v).2

end Weights

include H H' in
/-- The symbol estimates on a cap over a prepared buffer with its bounds. -/
theorem symbol_estimates (hM : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S →
      D.toOpticalSlab.gradLength (fun q => P.ι q.2) p ≤ M) (hM0 : 0 ≤ M) (hh : h ≤ 1/(128*129)) :
    D.SymbolEstimates (recordConst P K E) (weightConstant K E M) := by
  obtain ⟨hK,hE,h1,h2,h3⟩ := recordConst_le H H'
  have hη := D.η_pos.le
  have hK1 := H.one_le
  have hC {r : ℝ} (hr : r ≤ recordConst P K E) : r*η ≤ recordConst P K E * η :=
    const_mono (D := D) hr
  have hcut := PreparedBuffer.cut_input H H' hM hM0 hh
  have e1 := hC (r := K) (by linarith)
  have e2 := hC (r := 2*K) (by linarith)
  have e3 := hC (r := E) (by nlinarith [mul_nonneg hK hE])
  exact
  { C_pos := by linarith
    Ca_pos := fun a _ => zero_lt_one.trans_le (weightConstant_spec K E M a).1
    tau_le := fun p hp ν => (H.tau_sup p hp ν).trans e1
    metric_le := fun p hp ν => metric_sup H H' hp ν
    amplitude_le := fun p hp ν => (H.amplitude_sup hp ν).trans e2
    tau_increment := fun ν r hr θ hθ => tau_star H H' hr.2 hθ
    metric_increment := fun ν r hr θ hθ => metric_star H H' hr.2 hθ
    amplitude_increment := fun ν r hr θ hθ => amplitude_star H H' hr.2 hθ
    chi_increment := fun ν r hr θ hθ => ((H'.shear θ ν (le_trans hθ hr.2)).mono
      (fun _ _ => le_rfl) (mul_le_mul e3 hθ (norm_nonneg _) (mul_nonneg (by linarith) hη))).own
    d_increment_le := fun ν r hr θ hθ => d_star H H' hθ
    second_le := fun θ => second_star H H' θ
    logLapse_le := fun θ => log_star H H' θ
    d_trace := fun ν a v => (d_ray H ν a v).trans (ENNReal.ofReal_le_ofReal e1)
    b_space := fun θ => ((H.b_grad θ).mono (fun _ _ => le_rfl) e1).sec
    tau_space := fun θ => ((H.tau_grad θ).mono (fun _ _ => le_rfl) e1).sec
    normal_space := fun θ => ((H.normal_grad θ).mono (fun _ _ => le_rfl) e1).sec
    tau_angle := fun θ => tau_turn H H' θ
    b_angle := fun θ => b_star H H' θ
    weight_le := fun a _ q p hp ν => weight_sup hcut a q hp ν
    weight_increment := fun a _ q ν r hr θ hθ => weight_star hcut a q hr.2 hθ
    weight_space := fun a _ q θ => weight_grad hcut a q θ
    weight_angle := fun a _ q θ => weight_turn hcut a q θ
    amplitude_total := amplitude_all H H' }

end AngularCap
end Curvature.Optical.Buffer
