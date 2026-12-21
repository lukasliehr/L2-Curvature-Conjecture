import Curvature.WaveAtlas.Images.Bounds

/-!
# Images with fixed spatial margins

Lemma `st:fd203-3:images`. The two inclusion directions use
the forward displacement and the displacement of the full
inverse, respectively. All estimates use only the common time
and spatial radius, with no extremum over the chart family.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.L2Operator
open scoped Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas.Assignments

open Harmonic (X)
open Einstein (point spacePart)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R H Λ M T J a t : ℝ} {N N₁ : ℕ} {L : Layout Y r R N} {E : Layout Y r H N₁}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {C : Cutoffs L}
    (D : Assignments L E) (Q : PatchFamily P C T J) (ha : 0 < a) (hT : 2*a < T)
    (hc : Flow.c Λ*T ≤ r/32) (α : A) (k : D.Label)


include hT in
theorem target_point (x : X) :
    point t x ∈ (D.chart Q a ha α k).target ↔
      t ∈ Ioo (-(2*a)) (2*a) ∧ x ∈ (fun y => D.Ymap Q α k (t,y)) '' (D.extent k : Set X) := by
  rw [D.target_iff Q ha hT,Einstein.point_time,Einstein.spacePart_point]
  rfl

variable (ht : t ∈ Ioo (-(2*a)) (2*a))
include hT ht in
theorem target_inverse (x : X) :
    point t x ∈ (D.chart Q a ha α k).target ↔ D.Xmap Q α k (t,x) ∈ D.extent k := by
  have hh : t ∈ Ioo (-T) T := Ioo_subset_Ioo (neg_le_neg hT.le) hT.le ht
  rw [D.target_point Q ha hT,and_iff_right ht]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [D.inverse_forward Q α k hh]
  exact fun h => ⟨_,h,D.forward_inverse Q α k hh x⟩

include hc hT ht

theorem drift (x : X) :
    ‖D.Ymap Q α k (t,x) - x‖ < r/16 ∧ ‖D.Xmap Q α k (t,x) - x‖ < r/16 := by
  have hh : t ∈ Ioo (-T) T := Ioo_subset_Ioo (neg_le_neg hT.le) hT.le ht
  have hm := (mul_le_mul_of_nonneg_left (abs_lt.mpr hh).le (show 0 ≤ Flow.c Λ from sq_nonneg _)).trans hc
  have hu : Flow.c Λ*|t| < r/16 := by linarith [L.r_mem.1]
  exact ⟨(D.displacement Q α k hh x).trans_lt hu,(D.inverse_displacement Q α k hh x).trans_lt hu⟩

theorem inner_image (i : Index r H N₁) :
    (fun x => D.Ymap Q α (some i) (t,x)) '' ball (0:X) r ⊆ ball (0:X) (9*r/8) := by
  rintro _ ⟨x,hx,rfl⟩
  apply mem_ball_zero_iff.mpr
  have h := (D.drift Q hT hc α (some i) ht x).1
  linarith [norm_sub_norm_le (D.Ymap Q α (some i) (t,x)) x,
    mem_ball_zero_iff.mp hx,L.r_mem.1]

theorem ball_image (i : Index r H N₁) :
    ball (0:X) (9*r/8) ⊆
      (fun x => D.Ymap Q α (some i) (t,x)) '' ball (0:X) (5*r/4) := by
  intro x hx
  have hh : t ∈ Ioo (-T) T := Ioo_subset_Ioo (neg_le_neg hT.le) hT.le ht
  refine ⟨_,mem_ball_zero_iff.mpr ?_,D.forward_inverse Q α (some i) hh x⟩
  have h := (D.drift Q hT hc α (some i) ht x).2
  linarith [norm_sub_norm_le (D.Xmap Q α (some i) (t,x)) x,
    mem_ball_zero_iff.mp hx,L.r_mem.1]

theorem outer_image (i : Index r H N₁) :
    (fun x => D.Ymap Q α (some i) (t,x)) '' ball (0:X) (5*r/4) ⊆ ball (0:X) (3*r/2) := by
  rintro _ ⟨x,hx,rfl⟩
  apply mem_ball_zero_iff.mpr
  have h := (D.drift Q hT hc α (some i) ht x).1
  linarith [norm_sub_norm_le (D.Ymap Q α (some i) (t,x)) x,mem_ball_zero_iff.mp hx,
    L.r_mem.1]

theorem end_image :
    (Weighted.exterior (H+6+1) : Set X) ⊆
      (fun x => D.Ymap Q α none (t,x)) '' (Weighted.exterior (H+6) : Set X) := by
  intro x hx
  have hh : t ∈ Ioo (-T) T := Ioo_subset_Ioo (neg_le_neg hT.le) hT.le ht
  refine ⟨_,?_,D.forward_inverse Q α none hh x⟩
  change H+6 < ‖D.Xmap Q α none (t,x)‖
  have h := (D.drift Q hT hc α none ht x).2
  have hd := norm_sub_norm_le x (D.Xmap Q α none (t,x))
  rw [norm_sub_rev] at hd
  linarith [show H+6+1 < ‖x‖ from hx,L.r_mem.2]

theorem ball_target (i : Index r H N₁) :
    MapsTo (point t) (ball (0:X) (9*r/8)) (D.chart Q a ha α (some i)).target := by
  intro x hx
  rw [D.target_point Q ha hT,extent,ball_eq]
  exact ⟨ht,D.ball_image Q hT hc α ht i hx⟩

theorem end_target :
    MapsTo (point t) (Weighted.exterior (H+6+1)) (D.chart Q a ha α none).target :=
  fun x hx => (D.target_point Q ha hT α none x).mpr ⟨ht,D.end_image Q hT hc α ht hx⟩

end Curvature.WaveAtlas.Assignments
