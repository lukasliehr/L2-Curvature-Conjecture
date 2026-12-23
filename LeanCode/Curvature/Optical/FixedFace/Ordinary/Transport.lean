import Curvature.Optical.FixedFace.Ordinary.Gradient
import Curvature.Optical.FixedFace.Ordinary.Inequalities

/-!
# The transported section gradient of the trace

For `st:first-optical:fixed-ordinary:energy`. On the face `Lτ = -|χ|²-dτ`, also at the caps. The
transported gradient formula and the metric connection give the row for `∇_L^Pd_Pτ`. The term
`vLτ` keeps the derivative of n and is bounded through the trace row again.
-/

open Filter Function Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.FixedFace.Charts

open AngularGeometry (one one_apply two two_apply)
open AngularGeometry.NormalSlab
open Bel (ChartPoint ChartSpace)
open Cylinder (Base domain)
open Heat.Plane (X)
open NormalizedPhase.Interval
open PlaneEnergy (form)
open Projection
open Sharp.Frame (Smooth)
open Strategy (entry_le_norm)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ}
  (hs : s ∈ Ioc 0 S) {z : Base}

local notation "𝔭" => C.faceIn v z
local notation "φ" => screenFrame C v hs z

/-- The dual of a covector in an orthonormal section basis. -/
theorem _root_.Curvature.Optical.FixedFace.sharp_basis {s : ℝ} {H : PlaneEnergy K s}
    {b : Fin 2 → X} (hb : ∀ i j, (H.P z.1).g z.2 (b i) (b j) = if i = j then 1 else 0)
    (a : X →L[ℝ] ℝ) : sharp H z a = ∑ l, a (b l) • b l := by
  have hl : LinearIndependent ℝ b := by
    refine linearIndependent_iff'.mpr fun S c hc i hi => ?_
    have h := congrArg (fun y => (H.P z.1).g z.2 (b i) y) hc
    simpa [hb,hi] using h
  let e : Basis (Fin 2) ℝ X := basisOfLinearIndependentOfCardEqFinrank hl (by simp [X])
  have he (i) : e i = b i := by simp [e]
  refine (((H.P z.1).chart.invertible z.2 (mem_univ _)).inverse_apply_eq).mpr ?_
  refine ContinuousLinearMap.coe_injective (e.ext fun j => ?_)
  rw [ContinuousLinearMap.coe_coe,ContinuousLinearMap.coe_coe,he,map_sum,sum_apply]
  simp [hb]

/-- The function `Lτ` on the slab. -/
def traceRate (p : ChartPoint) : ℝ := fderivWithin ℝ C.tau (Lapse.slab S) p (L B C.U p)

theorem traceRate_smooth : ContDiffOn ℝ ∞ C.traceRate (Lapse.slab S) :=
  (C.tau_smooth.fderivWithin B.unique (by simp)).clm_apply C.L_contDiff

theorem L_onFace {g : ChartPoint → ℝ} (hg : ContDiffOn ℝ ∞ g (Lapse.slab S)) (hz : z ∈ domain s) :
    (C.plane v hs).L (fun y => g (C.faceIn v y)) z =
      fderivWithin ℝ g (Lapse.slab S) 𝔭 (L B C.U 𝔭) := by
  have h := (C.plane v hs).scalar (C.onFace v g) z
  rw [C.DL_onFace v hs hg hz,C.onFace_eq,C.onFace_eq] at h
  simp only [scalar,LinearEquiv.apply_symm_apply] at h
  exact h.symm

private theorem pair_basis {e : Fin 2 → X}
    (he : ∀ i j, ((C.plane v hs).P z.1).g z.2 (e i) (e j) = if i = j then 1 else 0)
    (P Q : ChartPoint → Chart.Form ChartSpace) :
    (C.plane v hs).pair (C.faceField v fun p => two (P p)) (C.faceField v fun p => two (Q p)) z =
      ∑ i, ∑ j, P 𝔭 (slope C v z (e i)) (slope C v z (e j)) *
        Q 𝔭 (slope C v z (e i)) (slope C v z (e j)) := by
  rw [pair_entries he,← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (finTwoArrowEquiv (Fin 2)) _ _ fun w => ?_
  rw [form_faceField,form_faceField]
  rfl

theorem pair_two (hz : z ∈ domain s) (P Q : ChartPoint → Chart.Form ChartSpace) :
    (C.plane v hs).pair (C.faceField v fun p => two (P p)) (C.faceField v fun p => two (Q p)) z =
      ∑ i, ∑ j, P 𝔭 (φ i) (φ j) * Q 𝔭 (φ i) (φ j) :=
  C.pair_basis v hs (C.plane_axes v hs hz) P Q

theorem pair_zero (hz : z ∈ domain s) (f g : ChartPoint → ℝ) :
    (C.plane v hs).pair (C.onFace v f) (C.onFace v g) z = f 𝔭 * g 𝔭 := by
  rw [pair_entries (C.plane_axes v hs hz),Fintype.sum_unique,onFace,onFace,form_faceField,
    form_faceField]
  rfl

/-- `Lτ = -|χ|²-dτ` on the face, the caps included. -/
theorem trace_transport : ∀ z ∈ domain s, C.traceRate (C.faceIn v z) =
    -(C.plane v hs).pair (C.shear v) (C.shear v) z -
      (C.plane v hs).pair (C.onFace v C.deltaMinus) (C.onFace v C.tau) z := by
  have h₁ : ContinuousOn (fun z => C.traceRate (C.faceIn v z)) (domain s) :=
    (C.traceRate_smooth.comp (C.faceIn_on v hs) (C.faceIn_maps v hs)).continuousOn
  have h₂ : ContinuousOn (fun z => -(C.plane v hs).pair (C.shear v) (C.shear v) z -
      (C.plane v hs).pair (C.onFace v C.deltaMinus) (C.onFace v C.tau) z) (domain s) :=
    ((C.plane v hs).pair_smooth (C.shear_smooth v hs) (C.shear_smooth v hs)).continuousOn.neg.sub
      ((C.plane v hs).pair_smooth (C.onFace_smooth v hs C.deltaMinus_smooth)
        (C.onFace_smooth v hs C.tau_smooth)).continuousOn
  have h (z : Base) (hz : z.1 ∈ Ioo 0 s) : C.traceRate (C.faceIn v z) =
      -(C.plane v hs).pair (C.shear v) (C.shear v) z -
        (C.plane v hs).pair (C.onFace v C.deltaMinus) (C.onFace v C.tau) z := by
    obtain ⟨q,hq,hf⟩ := C.interior_frame v hs hz
    have hz' : z ∈ domain s := ⟨Ioo_subset_Icc_self hz,mem_univ _⟩
    have hb := C.plane_axes v hs hz'
    have hr := C.row_trace q hf
    rw [hq] at hr
    have ht (i j) := (C.trace_entries v hs hz' i j).2.1
    have hτ := (C.trace_entries v hs hz' 0 0).1
    rw [C.shear_eq,C.pair_two v hs hz',C.pair_zero v hs hz',traceRate,hr]
    simp only [Fin.sum_univ_two,ht,Fin.isValue,↓reduceIte,zero_ne_one,one_ne_zero] at hτ ⊢
    linear_combination -C.tau (C.faceIn v z) * hτ
  exact fun z hz => le_antisymm (le_strip hs.1 h₁ h₂ (fun z hz => (h z hz).le) z hz)
    (le_strip hs.1 h₂ h₁ (fun z hz => (h z hz).ge) z hz)

include hs in
/-- The section derivative of a slab function on the face. -/
theorem dP_onFace {g : ChartPoint → ℝ} (hg : ContDiffOn ℝ ∞ g (Lapse.slab S)) (hz : z ∈ domain s)
    (u : X) : dP (fun y => g (C.faceIn v y)) z u = B.dx g 𝔭 (slope C v z u) := by
  have h := congrArg (fun U => form U fun _ => u) (C.gradient_onFace v hs hg hz)
  simp only [C.onFace_eq,gradient_scalar,sectionGradient,form_faceField] at h
  exact (form_covector _ _).symm.trans h

/-- The section derivative of `Lτ`. -/
theorem rate_derivative (hz : z ∈ domain s) (u : X) :
    dP (fun y => C.traceRate (C.faceIn v y)) z u =
      -((C.plane v hs).pair ((C.plane v hs).cov (C.shear v) (0,u)) (C.shear v) z +
        (C.plane v hs).pair (C.shear v) ((C.plane v hs).cov (C.shear v) (0,u)) z) -
      ((C.plane v hs).pair ((C.plane v hs).cov (C.onFace v C.deltaMinus) (0,u))
          (C.onFace v C.tau) z +
        (C.plane v hs).pair (C.onFace v C.deltaMinus)
          ((C.plane v hs).cov (C.onFace v C.tau) (0,u)) z) := by
  have hs' : ContDiffOn ℝ ∞ (fun y => C.traceRate (C.faceIn v y)) (domain s) :=
    C.traceRate_smooth.comp (C.faceIn_on v hs) (C.faceIn_maps v hs)
  have hχ := C.shear_smooth v hs
  have hD := C.onFace_smooth v hs C.deltaMinus_smooth
  have hT := C.onFace_smooth v hs C.tau_smooth
  have h₁ := ((C.plane v hs).pair_smooth hχ hχ).differentiableOn (by simp) z hz
  have h₂ := ((C.plane v hs).pair_smooth hD hT).differentiableOn (by simp) z hz
  have hu := domain_unique hs z hz
  refine (dP_eq hs' hz hs.1 u).trans ?_
  rw [fderivWithin_congr (C.trace_transport v hs) (C.trace_transport v hs z hz)]
  have h := (h₁.hasFDerivWithinAt.neg.sub h₂.hasFDerivWithinAt).fderivWithin hu
  refine (DFunLike.congr_fun h (0,u)).trans ?_
  rw [sub_apply,neg_apply,(C.plane v hs).pair_derivative hχ hχ hz,
    (C.plane v hs).pair_derivative hD hT hz]

theorem rate_bound (hz : z ∈ domain s) : |C.traceRate 𝔭| ≤
    20 * (C.raySize v hs z * (C.plane v hs).length (C.shear v) z) := by
  refine le_of_eq_of_le ?_ (C.trace_le v hs z hz)
  rw [PlaneEnergy.length,C.DL_onFace v hs C.tau_smooth hz,← PlaneEnergy.length,
    C.length_value v hs hz]
  rfl

/-- The section derivative of `Lτ` along a unit section vector. -/
theorem rate_slope_le (hz : z ∈ domain s) {e : Fin 2 → X}
    (he : ∀ i j, ((C.plane v hs).P z.1).g z.2 (e i) (e j) = if i = j then 1 else 0) (i : Fin 2) :
    |dP (fun y => C.traceRate (C.faceIn v y)) z (e i)| ≤ 2 * (C.raySize v hs z *
      (C.plane v hs).length ((C.plane v hs).gradient (C.shear v)) z) +
      2 * (C.raySize v hs z *
        (C.plane v hs).length ((C.plane v hs).gradient (C.onFace v C.deltaMinus)) z) +
      C.raySize v hs z *
        (C.plane v hs).length ((C.plane v hs).gradient (C.onFace v C.tau)) z := by
  have hc := C.shear_le v hs z
  have hτ : (C.plane v hs).length (C.onFace v C.tau) z ≤ 2 * C.raySize v hs z := by
    rw [C.length_value v hs hz]
    exact (C.trace_entries v hs hz 0 0).2.2.1.trans (by linarith only [hc])
  have hd : (C.plane v hs).length (C.onFace v C.deltaMinus) z ≤ C.raySize v hs z := by
    rw [C.length_value v hs hz]
    exact (C.ray_entries v hs hz 0 0).2.2.2
  have hn {r : ℕ} (F : Sharp.Frame.SlabField 0 r) := C.length_nonneg v hs F z
  have h {r : ℕ} (F G : Sharp.Frame.SlabField 0 r) {M : ℝ} (hM : (C.plane v hs).length G z ≤ M) :
      |(C.plane v hs).pair ((C.plane v hs).cov F (0,e i)) G z| ≤
        (C.plane v hs).length ((C.plane v hs).gradient F) z * M ∧
      |(C.plane v hs).pair G ((C.plane v hs).cov F (0,e i)) z| ≤
        M * (C.plane v hs).length ((C.plane v hs).gradient F) z :=
    ⟨(pair_bound he _ _).trans (mul_le_mul (cov_bound he F i) hM (hn _) (hn _)),
      (pair_bound he _ _).trans (mul_le_mul hM (cov_bound he F i) (hn _) ((hn _).trans hM))⟩
  have h₁ := (h (C.shear v) (C.shear v) hc).imp abs_le.mp abs_le.mp
  have h₂ := abs_le.mp (h (C.onFace v C.deltaMinus) (C.onFace v C.tau) hτ).1
  have h₃ := abs_le.mp (h (C.onFace v C.tau) (C.onFace v C.deltaMinus) hd).2
  rw [C.rate_derivative v hs hz]
  refine abs_le.mpr ⟨?_,?_⟩ <;> linarith only [h₁,h₂,h₃]

private theorem slope_row (hz : z ∈ domain s) {e : Fin 2 → X}
    (he : ∀ i j, ((C.plane v hs).P z.1).g z.2 (e i) (e j) = if i = j then 1 else 0)
    (w : Fin 1 → X) : form ((C.plane v hs).DL ((C.plane v hs).gradient (C.onFace v C.tau)) z) w =
      dP (fun y => C.traceRate (C.faceIn v y)) z (w 0) +
        C.traceRate 𝔭 * acceleration B 𝔭 (slope C v z (w 0)) -
          ∑ l, dP (fun y => C.tau (C.faceIn v y)) z (e l) * C.chi v z (w 0) (e l) := by
  have hf : ContDiffOn ℝ ∞ (fun y => C.tau (C.faceIn v y)) (domain s) :=
    C.tau_smooth.comp (C.faceIn_on v hs) (C.faceIn_maps v hs)
  have hn : B.n 𝔭 ≠ 0 := (B.n_pos (C.faceIn_maps v hs hz)).ne'
  have h₁ : dP ((C.plane v hs).L fun y => C.tau (C.faceIn v y)) z =
      dP (fun y => C.traceRate (C.faceIn v y)) z :=
    congrArg (fun g : X → ℝ => fderiv ℝ g z.2)
      (funext fun y => C.L_onFace v hs C.tau_smooth ⟨hz.1,mem_univ y⟩)
  have h₂ : dP (fun y => Real.log ((C.plane v hs).n y)) z (w 0) =
      acceleration B 𝔭 (slope C v z (w 0)) := C.dP_onFace v hs (log_smooth B) hz (w 0)
  have h₃ : (C.plane v hs).L (fun y => C.tau (C.faceIn v y)) z = C.traceRate 𝔭 :=
    C.L_onFace v hs C.tau_smooth hz
  have h₄ : ((C.plane v hs).n z)⁻¹ * dP (fun y => C.tau (C.faceIn v y)) z
      ((C.plane v hs).A z (w 0)) =
        ∑ l, dP (fun y => C.tau (C.faceIn v y)) z (e l) * C.chi v z (w 0) (e l) := by
    refine (congrArg (_ * ·) (C.drift_contract v hs hz _ _)).trans ?_
    refine (inv_mul_cancel_left₀ hn _).trans ?_
    rw [sharp_basis he,map_sum]
    exact Finset.sum_congr rfl fun l _ => map_smul _ _ _
  rw [C.onFace_eq,DL_gradient (C.plane v hs) hf hz,h₁,h₂,h₃,h₄]

private theorem slope_entry_le (hz : z ∈ domain s) {e : Fin 2 → X}
    (he : ∀ i j, ((C.plane v hs).P z.1).g z.2 (e i) (e j) = if i = j then 1 else 0)
    (hv : ∀ i, |acceleration B 𝔭 (slope C v z (e i))| ≤ C.totalSize v hs z)
    (hx : ∀ i j, |C.chi v z (e i) (e j)| ≤ C.raySize v hs z) (i : Fin 2) :
    |form ((C.plane v hs).DL ((C.plane v hs).gradient (C.onFace v C.tau)) z) fun _ => e i| ≤
      3 * (C.raySize v hs z *
        (C.plane v hs).length ((C.plane v hs).gradient (C.onFace v C.tau)) z) +
      20 * (C.raySize v hs z *
        ((C.plane v hs).length ((C.plane v hs).gradient (C.shear v)) z +
          (C.plane v hs).length ((C.plane v hs).gradient (C.onFace v C.deltaMinus)) z +
            C.totalSize v hs z ^ 2)) := by
  have hθ (l) : |dP (fun y => C.tau (C.faceIn v y)) z (e l)| ≤
      (C.plane v hs).length ((C.plane v hs).gradient (C.onFace v C.tau)) z := by
    have h := entry_le_norm (fun w : Fin 1 → Fin 2 =>
      form ((C.plane v hs).gradient (C.onFace v C.tau) z) (e ∘ w)) fun _ => l
    refine le_trans (le_of_eq ?_) (h.trans_eq (norm_array he _).symm)
    rw [C.onFace_eq,gradient_scalar,form_covector]
    rfl
  have hr : |C.traceRate 𝔭| ≤ 20 * (C.raySize v hs z * C.totalSize v hs z) :=
    (C.rate_bound v hs hz).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((C.shear_le v hs z).trans (C.raySize_le v hs z)) (C.raySize_nonneg v hs z)) (by norm_num))
  have h₁ := abs_le.mp (C.rate_slope_le v hs hz he i)
  have h₂ := product_bounds hr (hv i)
  have h₃ (l) := product_bounds (hθ l) (hx i l)
  have n₁ := mul_nonneg (C.raySize_nonneg v hs z)
    (C.length_nonneg v hs ((C.plane v hs).gradient (C.shear v)) z)
  have n₂ := mul_nonneg (C.raySize_nonneg v hs z)
    (C.length_nonneg v hs ((C.plane v hs).gradient (C.onFace v C.deltaMinus)) z)
  rw [C.slope_row v hs hz he,Fin.sum_univ_two]
  refine abs_le.mpr ⟨?_,?_⟩ <;> linarith only [h₁,h₂,h₃ 0,h₃ 1,n₁,n₂]

/-- The transported gradient row on the face. -/
theorem slope_le : ∀ z ∈ domain s,
    (C.plane v hs).length ((C.plane v hs).DL ((C.plane v hs).gradient (C.onFace v C.tau))) z ≤
      6 * (C.raySize v hs z *
        (C.plane v hs).length ((C.plane v hs).gradient (C.onFace v C.tau)) z) +
      40 * (C.raySize v hs z *
        ((C.plane v hs).length ((C.plane v hs).gradient (C.shear v)) z +
          (C.plane v hs).length ((C.plane v hs).gradient (C.onFace v C.deltaMinus)) z +
            C.totalSize v hs z ^ 2)) := by
  intro z hz
  have h := C.slope_entry_le v hs hz (C.plane_axes v hs hz)
    (fun i => (C.field_entries v hs hz i i).2.1) (fun i j => (C.ray_entries v hs hz i j).1)
  refine (length_bound (C.plane_axes v hs hz) fun w => le_of_eq_of_le ?_ (h (w 0))).trans
    (le_of_eq (by ring))
  refine congrArg (fun u => |form ((C.plane v hs).DL
    ((C.plane v hs).gradient (C.onFace v C.tau)) z) u|) (funext fun i => ?_)
  exact Fin.cases rfl (fun i => i.elim0) i

end Curvature.Optical.FixedFace.Charts
