import Curvature.Optical.Negative.Phase
import Curvature.Optical.Negative.Forms

/-!
# Normal optical data with negative time derivative

Definition 73.2 (`st:fm098-1:normal-optical-data`). The outgoing data,
the screen connection in all ambient directions and the extension
difference formula are those of `Negative.phase` and its `ScreenField`.
The second form of a time slice has the timelike minus sign. Both
arguments of each screen second form are projected.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Negative
open NormalFoliation
open Tensor (oneFormEquiv)

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {I : Opens ℝ} {a : Data (E := E) I M}
    {O : Set (I × M)} (f : Negative a O) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "S" => 𝓘(ℝ,E)

/-- The horizontal lift of the slice gradient of log n. -/
def acceleration (_f : Negative a O) : TangentField (ℝ × E) (I × M) :=
  a.smooth.cov a.T a.T

theorem acceleration_eq (p : I × M) : f.acceleration p = (0,Phase.logGradient a p) :=
  Phase.acceleration_T a p

def delta (p : I × M) : ℝ := f.phase.kappa p (f.V p : ℝ × E).2

def q : I × M → ℝ := act f.V (Real.log ∘ a.lapseValue)

abbrev d := f.phase.d

def nu := f.delta + f.q

theorem delta_eq (p : I × M) :
    f.delta p = a.second p.1 p.2 (f.V p : ℝ × E).2 (f.V p : ℝ × E).2 := rfl

theorem q_eq (hp : p ∈ O) :
    f.q p = a.h p.1 p.2 (Phase.logGradient a p) (f.V p : ℝ × E).2 := by
  rw [q, ← f.phase.log_lapse_N hp, a.metric_symm, Phase.acceleration_T, a.metric_apply]
  simp only [mul_zero, zero_mul, zero_add]

theorem d_eq (p : I × M) : f.d p = f.delta p - f.q p := rfl

theorem smooth_log_lapse (a : Data (E := E) I M) :
    ContMDiff A 𝓘(ℝ,ℝ) ∞ (Real.log ∘ a.lapseValue) := fun p =>
  (Real.contDiffAt_log.mpr (a.lapse_pos p).ne').comp_contMDiffAt (a.lapse_smooth p)

theorem smooth_q : ContMDiffOn A 𝓘(ℝ,ℝ) ∞ f.q O :=
  smooth_action a.smooth f.isOpen f.phase.smooth_N (smooth_log_lapse a).contMDiffOn

theorem smooth_delta : ContMDiffOn A 𝓘(ℝ,ℝ) ∞ f.delta O :=
  (f.phase.smooth_d.add f.smooth_q).congr fun _ _ => (sub_add_cancel _ _).symm

theorem smooth_nu : ContMDiffOn A 𝓘(ℝ,ℝ) ∞ f.nu O := f.smooth_delta.add f.smooth_q

/-- Screen part of k(V,·), represented by its projected extension. -/
def kappa := -(f.screen.lower (a.smooth.cov f.V a.T))

def v := f.screen.dP (Real.log ∘ a.lapseValue)

def kappaBar := f.kappa - f.v

def zeta := f.kappa + f.screen.dP (Real.log ∘ f.b)

def zetaBar := -f.kappaBar

def xi := f.kappa + f.v - f.zeta

theorem horizontal (x : (f.screen.fibre p).plane) :
    ((0:ℝ),(x.val : ℝ × E).2) = x.val :=
  Prod.ext ((Phase.horizontal_iff a p x.val).mp x.property.1).symm rfl

theorem kappa_apply (x : (f.screen.fibre p).plane) :
    oneFormEquiv _ (f.kappa p) x.val =
      a.second p.1 p.2 (f.V p : ℝ × E).2 (x.val : ℝ × E).2 := by
  change _ = f.phase.kappa p (x.val : ℝ × E).2
  rw [kappa, Pi.neg_apply, map_neg, LinearMap.neg_apply, f.screen.lower_apply,
    Screen.proj_eq _ x.property, f.phase.kappa_apply, f.horizontal x]

theorem v_apply (x : (f.screen.fibre p).plane) :
    oneFormEquiv _ (f.v p) x.val =
      a.h p.1 p.2 (Phase.logGradient a p) (x.val : ℝ × E).2 := by
  have he := mfderiv_comp p.2 ((smooth_log_lapse a).mdifferentiable (by simp) p)
    ((leaf_smooth p.1).mdifferentiable (by simp) p.2)
  rw [v, f.screen.dP_on _ x, Phase.logGradient,
    (a.riemannian p.1 p.1.property).toSmoothMetric.gradient_pairing]
  exact ((DFunLike.congr_fun he (x.val : ℝ × E).2).trans
    (congrArg (mvfderiv A (Real.log ∘ a.lapseValue) p)
      ((leaf_deriv p.1 p.2 (x.val : ℝ × E).2).trans (f.horizontal x)))).symm

theorem zeta_apply (x : (f.screen.fibre p).plane) :
    oneFormEquiv _ (f.zeta p) x.val =
      oneFormEquiv _ (f.kappa p) x.val + mvfderiv A (Real.log ∘ f.b) p x.val := by
  rw [zeta, Pi.add_apply, map_add, LinearMap.add_apply, f.screen.dP_on _ x]

theorem smooth_log_b : ContMDiffOn A 𝓘(ℝ,ℝ) ∞ (Real.log ∘ f.b) O := by
  intro p hp
  exact ((Real.contDiffAt_log.mpr (f.phase.positive_b hp).ne').comp_contMDiffAt
    (f.phase.smooth_b.contMDiffAt (f.isOpen.mem_nhds hp))).contMDiffWithinAt

/-- Restricted slice second form, outgoing and incoming null forms. -/
def kP := -(f.screen.second a.T)

def chiBar := f.screen.second f.B

def tauBar := f.screen.trace f.chiBar

private theorem neg_bilinear {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (F : Tensor V 0 2) (x y : V) :
    bilinear (-F) x y = -bilinear F x y := by
  rw [bilinear_apply, bilinear_apply, value, map_neg]

theorem kP_apply (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.kP p) x y =
      a.second p.1 p.2 (x.val : ℝ × E).2 (y.val : ℝ × E).2 := by
  letI := tangent_finite A p
  rw [kP, Pi.neg_apply, neg_bilinear,
    f.screen.second_apply, Screen.proj_eq _ x.property, Screen.proj_eq _ y.property,
    a.second_apply, f.horizontal x, f.horizontal y]

theorem chiBar_apply (p : I × M) (x y : TangentSpace A p) :
    letI := tangent_finite A p
    bilinear (f.chiBar p) x y = a.metric p (a.smooth.vectorDerivative f.B p
      ((f.screen.fibre p).proj x)) ((f.screen.fibre p).proj y) :=
  f.screen.second_apply _ _ _ _

variable (b₀ : Basis ι ℝ (ℝ × E))

theorem isForm_kappa : f.screen.IsForm b₀ f.kappa :=
  (f.screen.isForm_lower b₀ (a.smooth.cov_smooth f.isOpen f.phase.smooth_N
    a.T_smooth.contMDiffOn)).neg

theorem isForm_v : f.screen.IsForm b₀ f.v :=
  f.screen.isForm_dP b₀ (smooth_log_lapse a).contMDiffOn

theorem isForm_kappaBar : f.screen.IsForm b₀ f.kappaBar :=
  (f.isForm_kappa b₀).sub (f.isForm_v b₀)

theorem isForm_zeta : f.screen.IsForm b₀ f.zeta :=
  (f.isForm_kappa b₀).add (f.screen.isForm_dP b₀ f.smooth_log_b)

theorem isForm_zetaBar : f.screen.IsForm b₀ f.zetaBar := (f.isForm_kappaBar b₀).neg

theorem isForm_xi : f.screen.IsForm b₀ f.xi :=
  ((f.isForm_kappa b₀).add (f.isForm_v b₀)).sub (f.isForm_zeta b₀)

theorem isForm_kP : f.screen.IsForm b₀ f.kP :=
  (f.screen.isForm_second b₀ a.T_smooth.contMDiffOn).neg

theorem isForm_chiBar : f.screen.IsForm b₀ f.chiBar :=
  f.screen.isForm_second b₀ f.phase.smooth_Lbar

theorem smooth_tauBar : ContMDiffOn A 𝓘(ℝ,ℝ) ∞ f.tauBar O :=
  f.screen.smooth_trace (f.isForm_chiBar (finBasis ℝ _)).1

theorem traces (hp : p ∈ O) {e : Basis ι ℝ (f.screen.fibre p).plane}
    (he : Observer.OrthoFrame (f.screen.fibre p).gamma e) :
    letI := tangent_finite A p
    f.tau p = ∑ i, bilinear (f.chi p) (e i) (e i) ∧
    f.tauBar p = ∑ i, bilinear (f.chiBar p) (e i) (e i) := by
  letI := tangent_finite A p
  exact ⟨(f.screen.validAt hp).trace_sum he _, (f.screen.validAt hp).trace_sum he _⟩

/-- Spatial lengths use the Riemannian metric on the corresponding leaf. -/
def spatialNorm (_f : Negative a O) {r s : ℕ} (p : I × M)
    (F : Tensor (TangentSpace S p.2) r s) : ℝ :=
  (a.riemannian p.1 p.1.property).tensorNorm F

/-- Screen lengths contract every covariant slot in γ. -/
def screenNorm {r : ℕ} (F : Tensor.Field (ℝ × E) (I × M) 0 r) (p : I × M) : ℝ :=
  Real.sqrt (f.screen.normSq F p)

theorem screenNorm_eq (hp : p ∈ O) {r : ℕ} (F : Tensor.Field (ℝ × E) (I × M) 0 r) :
    letI := tangent_finite A p
    f.screenNorm F p =
      Tensor.metricNorm (f.screen.validAt hp).screenFlat ((f.screen.fibre p).restrict r (F p)) := by
  letI := tangent_finite A p
  rw [screenNorm, ScreenField.normSq, f.screen.pair_restrict hp]
  rfl

end Curvature.Optical.Negative
