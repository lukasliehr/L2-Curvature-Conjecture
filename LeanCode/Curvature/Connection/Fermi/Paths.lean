import Curvature.Connection.Fermi.Equation
import Curvature.Connection.Fermi.Gradients
import Curvature.Elliptic.Gauge.Rotation

/-!
# Frame coefficients on one Fermi interval

Lemma `st:fd198-1:fermi-paths`. The matrix `n g⁻¹ k` is a smooth path in every `H^r`, so the Fermi
frame is the solution of a linear equation and a smooth path in every `C_b^r`. The logarithm is one
through the continuous representative in the space `X` and its gradient paths. The rotated frame is
the product `E = F exp φ`, and its gradient is `(D_x F) exp φ + F d exp(φ)[D_x φ]`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
open scoped Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Connection.Fermi

open Coulomb
open Coulomb.Leaf
open Coulomb.Window (BoundedPath SobolevPath LebesguePath product bounded_slices matrix_solution
  matrix_unique)
open Harmonic (X)
open Optical
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Sobolev (axis classicalGradient)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {J : Time.Domain} (P : SlabMetric J)

/-- The bounds and the coefficient paths of a smooth Cartesian normal product over the compact
interval `[s,b]` of positive length. The constant `l` compares the metric with the Euclidean one and
`c` is a lower bound of the lapse. -/
structure ProductPaths (s b l c : ℝ) : Prop where
  lt : s < b
  carrier : J.carrier = Icc s b
  one_le : 1 ≤ l
  pos : 0 < c
  comparable : ∀ r : J, MetricWeights.Comparable (Leaf.metric P r) l
  lapse : ∀ t ∈ Icc s b, ∀ x : X, c ≤ P.n (t, x) ∧ P.n (t, x) ≤ 1
  bounded_metric : ∀ r, BoundedPath s b ⊤ r (array P)
  bounded_inverse : ∀ r, BoundedPath s b ⊤ r fun t x => (array P t x)⁻¹
  bounded_lapse : ∀ r, BoundedPath s b ⊤ r fun t x => P.n (t, x)
  bounded_reciprocal : ∀ r, BoundedPath s b ⊤ r fun t x => (P.n (t, x))⁻¹
  metric_path : ∀ r, SobolevPath s b ⊤ r fun t => classicalGradient (array P t)
  lapse_path : ∀ r, SobolevPath s b ⊤ r fun t => classicalGradient fun x : X => P.n (t, x)
  second_path : ∀ r, SobolevPath s b ⊤ r (Leaf.secondArray P)

/-- A Fermi frame `F` with orthonormal values at the left end, a skew logarithm `φ` and the frame
`e_j = F_i (exp φ)^i_j`, with the given norm paths. -/
structure RotatedFrame (s b : ℝ) (F : Fin 3 → Event → X) (φ : Event → Mat₃)
    (e : Fin 3 → Event → X) : Prop where
  smooth_frame : ∀ i, Slab.Smooth J.carrier (F i)
  fermi : ∀ i, Leaf.Fermi P (lift (F i))
  initial : ∀ x i j, P.h (s, x) (F i (s, x)) (F j (s, x)) = if i = j then 1 else 0
  smooth_angle : Slab.Smooth J.carrier φ
  skew : ∀ p ∈ P.slab, φ p ∈ Skew₃
  frame_path : ∀ r, SobolevPath s b ⊤ r fun t => classicalGradient fun x : X =>
    frameArray fun i => F i (t, x)
  angle_path : ∀ r, SobolevPath s b ⊤ r fun t => classicalGradient fun x : X => φ (t, x)
  angle_elliptic : EllipticPath s b ⊤ fun t (x : X) => φ (t, x)
  rotation : ∀ p ∈ P.slab, ∀ j, e j p = ∑ i, NormedSpace.exp (φ p) i j • F i p

variable {P} {s b l c : ℝ}

/-- Buffer data on an interval of positive length have these paths. -/
theorem productPaths_of_buffer {C_S H : ℝ} (B : BufferData s b c l C_S H) (hs : s < b) :
    ProductPaths B.space s b l c where
  lt := hs
  carrier := B.full hs
  one_le := B.one_le
  pos := B.c_pos
  comparable r := B.comparable r.val (B.full hs ▸ r.property)
  lapse := B.lapse
  bounded_metric := B.bounded_metric
  bounded_inverse := B.bounded_inverse
  bounded_lapse := B.bounded_lapse
  bounded_reciprocal := B.bounded_reciprocal
  metric_path := B.metric_path
  lapse_path := B.lapse_path
  second_path := B.second_path

namespace ProductPaths

variable (h : ProductPaths P s b l c)
include h

/-- A time in the interval as a point of the time domain. -/
theorem mem {t : ℝ} (ht : t ∈ Icc s b) : t ∈ J.carrier := h.carrier ▸ ht

theorem coefficient_path (r : ℕ) : SobolevPath s b ⊤ r (Leaf.coefficient P) :=
  SobolevPath.apply₂ (ContinuousLinearMap.lsmul ℝ ℝ) (h.bounded_lapse r)
    (SobolevPath.apply₂ product (h.bounded_inverse r) (h.second_path r))

theorem coefficient_continuous {t : ℝ} (ht : t ∈ Icc s b) :
    Continuous (Leaf.coefficient P t) := by
  have hk : Continuous (Leaf.secondArray P t) := by
    have hs := (components₂_smooth (Leaf.k_smooth P ⟨t, h.mem ht⟩)).continuous
    rwa [← Leaf.secondArray_eq] at hs
  exact (((h.bounded_lapse 0).contDiff ht).continuous).smul
    ((((h.bounded_inverse 0).contDiff ht).continuous).mul hk)

omit h in
private theorem linear_bound {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →ₗ[ℝ] G) :
    ∃ C, 0 ≤ C ∧ ∀ v, ‖L v‖ ≤ C * ‖v‖ :=
  ⟨‖L.toContinuousLinearMap‖, norm_nonneg _, L.toContinuousLinearMap.le_opNorm⟩

/-- An orthonormal frame has bounded coefficients. -/
theorem frame_bound {F : Fin 3 → Event → X} {t : ℝ} (ht : t ∈ Icc s b)
    (ho : ∀ x i j, P.h (t, x) (F i (t, x)) (F j (t, x)) = if i = j then 1 else 0) :
    ∃ C, ∀ x, ‖frameArray fun i => F i (t, x)‖ ≤ C := by
  have hl : 0 < l := zero_lt_one.trans_le h.one_le
  obtain ⟨C, hC, hb⟩ := linear_bound frameLinear
  refine ⟨C * √l, fun x => (hb fun i => F i (t, x)).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg l)).mpr fun i => ?_
  refine Real.le_sqrt_of_sq_le ?_
  have hc := (h.comparable ⟨t, h.mem ht⟩ x (F i (t, x))).1
  have hi : Leaf.metric P ⟨t, h.mem ht⟩ x (F i (t, x)) (F i (t, x)) = 1 :=
    (ho x i i).trans (if_pos rfl)
  rw [hi] at hc
  calc ‖F i (t, x)‖ ^ 2 = l * (l⁻¹ * ‖F i (t, x)‖ ^ 2) := by
        rw [mul_inv_cancel_left₀ hl.ne']
    _ ≤ l * 1 := mul_le_mul_of_nonneg_left hc hl.le
    _ = l := mul_one l

end ProductPaths

namespace RotatedFrame

variable {F e : Fin 3 → Event → X} {φ : Event → Mat₃}

theorem frame_smooth (h : ProductPaths P s b l c) (hF : RotatedFrame P s b F φ e) {t : ℝ}
    (ht : t ∈ Icc s b) : ContDiff ℝ ∞ fun x : X => frameArray fun i => F i (t, x) :=
  linear_contDiff frameLinear (contDiff_pi.mpr fun i => (hF.smooth_frame i).spatial (h.mem ht))

theorem angle_smooth (h : ProductPaths P s b l c) (hF : RotatedFrame P s b F φ e) {t : ℝ}
    (ht : t ∈ Icc s b) : ContDiff ℝ ∞ fun x : X => φ (t, x) :=
  hF.smooth_angle.spatial (h.mem ht)

/-- The Fermi equation in matrix form on the compact interval. -/
theorem equation (h : ProductPaths P s b l c) (hF : RotatedFrame P s b F φ e) {t : ℝ}
    (ht : t ∈ Icc s b) (x : X) : HasDerivWithinAt (fun u => frameArray fun i => F i (u, x))
      (Leaf.coefficient P t x * frameArray fun i => F i (t, x)) (Icc s b) t :=
  (frame_equation P hF.smooth_frame hF.fermi ⟨t, h.mem ht⟩ x).mono h.carrier.ge

/-- The Fermi frame is a path in every `C_b^r`. -/
theorem frame_bounded (h : ProductPaths P s b l c) (hF : RotatedFrame P s b F φ e) (r : ℕ) :
    BoundedPath s b ⊤ r fun t (x : X) => frameArray fun i => F i (t, x) := by
  have hs : s ∈ Icc s b := left_mem_Icc.mpr h.lt.le
  have hD (r : ℕ) : ∃ u : Connection.Buffer.H r (Sobolev.Gradient 3 Mat₃),
      Connection.Buffer.H.value r u =ᵐ[volume] classicalGradient fun x : X =>
        frameArray fun i => F i (s, x) := by
    obtain ⟨G, -, hG⟩ := hF.frame_path r
    exact ⟨G s, hG s hs⟩
  obtain ⟨M, hM, -, hMB, hMd⟩ := matrix_solution h.lt h.coefficient_path
    (fun t ht => h.coefficient_continuous ht)
    (initial_bounded (hF.frame_smooth h hs) (h.frame_bound hs hF.initial) hD)
  refine (hMB r).congr fun t ht => funext fun x => ?_
  have hc : ContinuousOn (fun u => Leaf.coefficient P u x) (Icc s b) :=
    (((h.coefficient_path (0 + 2)).bounded fun _ hu => h.coefficient_continuous hu).at_point
      h.lt x).continuousOn
  exact matrix_unique (G := fun _ => 0) h.lt hc continuousOn_const
    (M := fun u => frameArray fun i => F i (u, x)) (N := fun u => M u x) (congrFun hM x).symm
    (fun u hu => (hF.equation h hu x).congr_deriv (add_zero _).symm)
    (fun u hu => (hMd u hu x).congr_deriv (add_zero _).symm) ht

/-- The logarithm is a path in every `C_b^r`. -/
theorem angle_bounded (h : ProductPaths P s b l c) (hF : RotatedFrame P s b F φ e) (r : ℕ) :
    BoundedPath s b ⊤ r fun t (x : X) => φ (t, x) :=
  bounded_slices h.lt.le (fun _ ht => hF.angle_smooth h ht)
    (hF.angle_elliptic.bounded fun _ ht => (hF.angle_smooth h ht).continuous) hF.angle_path r

/-- The coefficient matrix of the rotated frame is `E = F exp φ`. -/
theorem rotated_array (h : ProductPaths P s b l c) (hF : RotatedFrame P s b F φ e) {t : ℝ}
    (ht : t ∈ Icc s b) (x : X) : (frameArray fun i => e i (t, x)) =
      (frameArray fun i => F i (t, x)) * NormedSpace.exp (φ (t, x)) := by
  ext a j
  change e j (t, x) a = _
  rw [hF.rotation (t, x) ⟨h.mem ht, mem_univ _⟩ j, WithLp.ofLp_sum, Finset.sum_apply,
    Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem exponential_bounded (h : ProductPaths P s b l c) (hF : RotatedFrame P s b F φ e) (r : ℕ) :
    BoundedPath s b ⊤ r fun t (x : X) => NormedSpace.exp (φ (t, x)) :=
  (hF.angle_bounded h r).comp Elliptic.Gauge.exp_smooth

theorem rotated_bounded (h : ProductPaths P s b l c) (hF : RotatedFrame P s b F φ e) (r : ℕ) :
    BoundedPath s b ⊤ r fun t (x : X) => frameArray fun i => e i (t, x) :=
  (BoundedPath.apply₂ product (hF.frame_bounded h r) (hF.exponential_bounded h r)).congr
    fun _ ht => funext fun x => hF.rotated_array h ht x

theorem rotated_gradient (h : ProductPaths P s b l c) (hF : RotatedFrame P s b F φ e) (r : ℕ) :
    SobolevPath s b ⊤ r fun t => classicalGradient fun x : X => frameArray fun i => e i (t, x) := by
  have hg := gradient_apply₂ product (fun _ ht => hF.frame_smooth h ht)
    (fun _ ht => Elliptic.Gauge.exp_smooth.comp (hF.angle_smooth h ht)) (hF.frame_bounded h r)
    (hF.exponential_bounded h r) (hF.frame_path r)
    (gradient_comp Elliptic.Gauge.exp_smooth (fun _ ht => hF.angle_smooth h ht)
      (hF.angle_bounded h r) (hF.angle_path r))
  exact hg.congr fun _ ht => congrArg classicalGradient (funext fun x => hF.rotated_array h ht x)

end RotatedFrame

/-- **Lemma `st:fd198-1:fermi-paths`.** The Fermi frame `F`, the logarithm `φ` and the rotated frame
`E` are smooth paths in every `C_b^r`, the gradient of `E` is one in every `H^r`, and `φ` is one in
`L⁶`. The connection satisfies `D_t ∂_i = (∂_i n)T - n k_i^j ∂_j`, and `Ḟ = n g⁻¹ k F`. The frame
`F` stays orthonormal. -/
theorem fermi_paths (h : ProductPaths P s b l c) {F e : Fin 3 → Event → X} {φ : Event → Mat₃}
    (hF : RotatedFrame P s b F φ e) :
    (∀ r : ℕ, BoundedPath s b ⊤ r (fun t (x : X) => frameArray fun i => F i (t, x)) ∧
      BoundedPath s b ⊤ r (fun t (x : X) => φ (t, x)) ∧
      BoundedPath s b ⊤ r (fun t (x : X) => frameArray fun i => e i (t, x)) ∧
      SobolevPath s b ⊤ r fun t => classicalGradient fun x : X => frameArray fun i => e i (t, x)) ∧
    LebesguePath 6 s b ⊤ (fun t (x : X) => φ (t, x)) ∧
    (∀ (q : J × X) (i : Fin 3),
      P.lorentzian.toSmoothMetric.vectorDerivative (Leaf.constant (axis i)) q (timeField q) =
        fderiv ℝ (fun y : X => P.n (q.1.val, y)) q.2 (axis i) • Leaf.T P q -
          P.n (q.1.val, q.2) • ∑ j, mixedSecond P q.1.val q.2 i j • Leaf.constant (axis j) q) ∧
    (∀ t ∈ Icc s b, ∀ x : X, HasDerivWithinAt (fun u => frameArray fun i => F i (u, x))
      (P.n (t, x) • ((array P t x)⁻¹ * Leaf.secondArray P t x) * frameArray fun i => F i (t, x))
      (Icc s b) t) ∧
    ∀ t ∈ Icc s b, ∀ x i j, P.h (t, x) (F i (t, x)) (F j (t, x)) = if i = j then 1 else 0 :=
  ⟨fun r => ⟨hF.frame_bounded h r, hF.angle_bounded h r, hF.rotated_bounded h r,
      hF.rotated_gradient h r⟩, hF.angle_elliptic.six, time_coordinate P,
    fun _ ht x => hF.equation h ht x, fun _ ht x i j =>
      frame_orthonormal P h.carrier hF.smooth_frame hF.fermi hF.initial ht x i j⟩

end Curvature.Connection.Fermi
