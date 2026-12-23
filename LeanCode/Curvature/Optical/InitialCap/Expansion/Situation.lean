import Curvature.Optical.InitialCap.Lapse
import Curvature.Optical.InitialCap.Expansion.Positive

/-!
# The uniform family of all prepared sections

For Lemma `st:fd096-3:expansion`. An index consists of a cap input of small size, a rotation
frame, the initial lapse, a level of the phase, coordinates of the level and a round unit
direction. One constant serves all of them.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open Sobolev (axis classicalGradient)
open DiagonalCaps (H1real)
open Annulus (CutoffInput Parameters)
open PreparedInitial.Seed (Choices)
open Elliptic.ScalarChart (tensorSquare)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

theorem Common.mono {C : Slice} {K K' η : ℝ} (h : Common C K η) (hη : 0 ≤ η) (hK : K ≤ K') :
    Common C K' η := by
  have h₁ : K * η ≤ K' * η := mul_le_mul_of_nonneg_right hK hη
  have h₂ := ENNReal.ofReal_le_ofReal h₁
  refine ⟨h.regular,fun w x => (h.close w x).trans h₁,fun w x => (h.error w x).trans h₁,
    fun w => (h.dnormal w).trans h₂,fun w => (h.dtheta w).trans h₂,
    fun w v S => (h.trace w v S).trans h₂,fun w x => (h.near w x).trans h₁,h.core,
    fun w => (h.outer_tau w).trans h₂,fun w => (h.outer_b w).trans h₂,fun w v S => ?_⟩
  obtain ⟨q,hq,hw,ht⟩ := h.normal w v S
  exact ⟨q,hq,hw.mono h₁,ht⟩

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The maximal lapse equation of a prepared input with limit one. -/
structure InitialLapse (D : CutoffInput p) (n : Ambient → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ n
  positive : ∀ x, 0 < n x
  decay : Tendsto n (cocompact Ambient) (𝓝 1)
  equation : ∀ x, Harmonic.laplacian (chart_metric D).riemannian n x =
    n x * tensorSquare (chart_metric D) D.l x

/-- A level of a prepared slice with coordinates and a round unit direction. -/
structure Situation (P : Choices p) (ε : ℝ) where
  D : CutoffInput p
  hs : D.d.η.toReal ≤ P.threshold
  small : D.d.η.toReal ≤ ε
  B : StripSelection.Frame
  n : Ambient → ℝ
  lapse : InitialLapse D n
  C : Slice
  slice_eq : C = slice P D hs B lapse.smooth lapse.positive
  w : Sphere
  v : ℝ
  S : Section C.u w v
  e : planeAt w
  unit : ‖e‖ = 1

/-- One constant for all inputs of small size. -/
structure Constants (P : Choices p) (K ε : ℝ) : Prop where
  one : 1 ≤ K
  pos : 0 < ε
  unit : ε ≤ 1
  small : K * ε ≤ 1/16
  below : ε ≤ P.threshold
  metric : ∀ (D : CutoffInput p) x, ‖D.h x - 1‖ ≤ K * D.d.η.toReal
  dmetric : ∀ (D : CutoffInput p) j k l,
    H1real (fun x => fderiv ℝ D.h x (axis j) k l) ≤ ENNReal.ofReal (K * D.d.η.toReal)
  second : ∀ (D : CutoffInput p) j k,
    H1real (fun x => D.l x j k) ≤ ENNReal.ofReal (K * D.d.η.toReal)
  lapse : ∀ (D : CutoffInput p) (n : Ambient → ℝ), D.d.η.toReal ≤ ε → InitialLapse D n →
    (∀ x, n x ∈ Icc (1/2:ℝ) 1) ∧
      H1real (classicalGradient n) ≤ ENNReal.ofReal (K * D.d.η.toReal)
  common : ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold) (B : StripSelection.Frame)
    {n : Ambient → ℝ} (hn : ContDiff ℝ ∞ n) (hp : ∀ x, 0 < n x),
    D.d.η.toReal ≤ ε → Common (slice P D hs B hn hp) K D.d.η.toReal

theorem constants (P : Choices p) : ∃ K ε : ℝ, Constants P K ε := by
  obtain ⟨K₁,ε₁,hK₁,hε₁,hu,hc⟩ := common_positive P
  obtain ⟨A₂,hA₂,hl⟩ := physical_low p
  obtain ⟨ε₃,C₃,hε₃,hC₃,hn⟩ := lapse p
  let K := K₁ + A₂ + C₃
  have hK : 1 ≤ K := by change 1 ≤ K₁ + A₂ + C₃; linarith
  have hk : 0 < K := zero_lt_one.trans_le hK
  have hη (D : CutoffInput p) : 0 ≤ D.d.η.toReal := ENNReal.toReal_nonneg
  have h₂ (D : CutoffInput p) : A₂ * D.d.η.toReal ≤ K * D.d.η.toReal :=
    mul_le_mul_of_nonneg_right (by change A₂ ≤ K₁ + A₂ + C₃; linarith) (hη D)
  refine ⟨K,min (min ε₁ ε₃) (min (1/(16*K)) P.threshold),hK,
    lt_min (lt_min hε₁ hε₃) (lt_min (by positivity) P.threshold_pos),
    ((min_le_left _ _).trans (min_le_left _ _)).trans hu,?_,
    (min_le_right _ _).trans (min_le_right _ _),fun D x => ((hl D).1 x).trans (h₂ D),
    fun D j k l => ((hl D).2.1 j k l).trans (ENNReal.ofReal_le_ofReal (h₂ D)),
    fun D j k => ((hl D).2.2.1 j k).trans (ENNReal.ofReal_le_ofReal (h₂ D)),
    fun D n hs h => ?_,fun D hs B n hn' hp he => ?_⟩
  · refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hk.le).trans ?_
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · have h₁ : D.d.η.toReal ≤ 1 := hs.trans (((min_le_left _ _).trans (min_le_left _ _)).trans hu)
    obtain ⟨h₃,h₄⟩ := hn D n (hs.trans ((min_le_left _ _).trans (min_le_right _ _)))
      h.smooth h.decay h.equation
    refine ⟨h₃,(le_self_add.trans h₄).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    refine mul_le_mul (by change C₃ ≤ K₁ + A₂ + C₃; linarith) ?_ (sq_nonneg _) hk.le
    rw [sq]
    exact mul_le_of_le_one_left (hη D) h₁
  · rcases (hη D).eq_or_lt with hz | hz
    · rw [← hz]
      exact (slice_affine P D hs B hz.symm hn' hp).common K
    · exact (hc D hs B hn' hp hz (he.trans ((min_le_left _ _).trans (min_le_left _ _)))).mono
        (hη D) (by change K₁ ≤ K₁ + A₂ + C₃; linarith)

namespace Constants
variable {P : Choices p} {K ε : ℝ} (U : Constants P K ε)

include U in
theorem common_at (s : Situation P ε) : Common s.C K s.D.d.η.toReal := by
  rw [s.slice_eq]
  exact U.common s.D s.hs s.B s.lapse.smooth s.lapse.positive s.small

/-- The uniform family of all sections. -/
def family : Family (Situation P ε) where
  η s := s.D.d.η.toReal
  C s := s.C
  w s := s.w
  v s := s.v
  S s := s.S
  e s := s.e
  K := K
  one := U.one
  nonneg _ := ENNReal.toReal_nonneg
  small s := (mul_le_mul_of_nonneg_left s.small (zero_le_one.trans U.one)).trans U.small
  unit s := s.unit
  regular s := (U.common_at s).regular
  close s := (U.common_at s).close s.w
  metric s := by rw [s.slice_eq]; exact U.metric s.D
  dmetric s := by rw [s.slice_eq]; exact U.dmetric s.D
  second s := by rw [s.slice_eq]; exact U.second s.D
  lapse s := by rw [s.slice_eq]; exact (U.lapse s.D s.n s.small s.lapse).1
  dlapse s := by rw [s.slice_eq]; exact (U.lapse s.D s.n s.small s.lapse).2
  error s := (U.common_at s).error s.w
  dnormal s := (U.common_at s).dnormal s.w
  dtheta s := (U.common_at s).dtheta s.w
  trace s := (U.common_at s).trace s.w s.v s.S

/-- The normal derivatives on the uniform family. -/
def normal : U.family.Normal where
  B := K
  nonneg := zero_le_one.trans U.one
  near s := (U.common_at s).near s.w
  core s := (U.common_at s).core s.w
  outer_tau s := (U.common_at s).outer_tau s.w
  outer_b s := (U.common_at s).outer_b s.w
  q s := ((U.common_at s).normal s.w s.v s.S).choose
  smooth s := ((U.common_at s).normal s.w s.v s.S).choose_spec.1
  weak s := ((U.common_at s).normal s.w s.v s.S).choose_spec.2.1
  trace s := ((U.common_at s).normal s.w s.v s.S).choose_spec.2.2

end Constants

end Curvature.Optical.InitialCap
