import Curvature.Initial.ForcedStrip.Phase.Basic

/-!
# Image, inverse and leaves on the two-sided closed strip

For `st:initial-angular:setting` (S2), use the given normal
coordinate of the rotated Cartesian frame. The leaf chart and
its inverse use all horizontal points, with no disk restriction.
-/

open Filter Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.Phase

open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane Label Φ slope point horizontal vertical)
open Continuity (box times Prefix)
open Sobolev (axis)

variable (F : Phase) (w : Sphere) {s : ℝ} {x : Ambient} {z : Label}

theorem mem (hz : z ∈ box 2) : F.X w z ∈ F.S w := mem_image_of_mem _ hz

theorem u_X (hz : z ∈ box 2) : F.u (F.X w z,w) = z.1 := F.inverse w z hz

theorem foot_X (z : Label) : F.foot w (F.X w z) = z.2 :=
  EntireGraph.foot_right (F.orthogonal w) z.2 _

theorem height_X (z : Label) : ⟪F.X w z,w.val⟫ = F.f w z :=
  Local.height_axis (F.orthogonal w) (F.last w) z.2 _

theorem height (x : Ambient) : EntireGraph.height (F.Q w) x = ⟪x,w.val⟫ := by
  have he := Local.height_axis (F.orthogonal w) (F.last w) (F.foot w x)
    (EntireGraph.height (F.Q w) x)
  rw [foot,EntireGraph.project (F.orthogonal w)] at he
  exact he.symm

theorem labels_X (hz : z ∈ box 2) : F.labels w (F.X w z) = z :=
  Prod.ext (F.u_X w hz) (F.foot_X w z)

theorem labels_mem (hx : x ∈ F.S w) : F.labels w x ∈ box 2 := by
  obtain ⟨z,hz,rfl⟩ := hx
  rwa [F.labels_X w hz]

theorem X_labels (hx : x ∈ F.S w) : F.X w (F.labels w x) = x := by
  obtain ⟨z,hz,rfl⟩ := hx
  rw [F.labels_X w hz]

theorem bijective : BijOn (F.X w) (box 2) (F.S w) :=
  (show LeftInvOn (F.labels w) (F.X w) (box 2) from fun _ hz =>
    F.labels_X w hz).injOn.bijOn_image

theorem region (x : Ambient) : x ∈ F.S w ↔
    -2 ≤ ⟪x,w.val⟫ ∧ ⟪x,w.val⟫ ≤ F.f w (2,F.foot w x) := by
  let y := euclideanOperator (F.Q w)ᵀ x
  have he : x ∈ F.S w ↔ y ∈ Continuity.region 2 (F.f w) := by
    constructor
    · rintro ⟨z,hz,he⟩
      refine ⟨z,hz,?_⟩
      unfold y
      rw [← he,X,← euclideanOperator_mul,F.orthogonal,euclideanOperator_one]
    · rintro ⟨z,hz,he⟩
      refine ⟨z,hz,?_⟩
      rw [X,he]
      unfold y
      rw [← euclideanOperator_mul,mul_eq_one_comm.mp (F.orthogonal w),euclideanOperator_one]
  rw [he,(F.pre w).mem_region,← F.height w x]
  rfl

theorem inside_iff (x : Ambient) : x ∈ F.inside w ↔
    -2 < ⟪x,w.val⟫ ∧ ⟪x,w.val⟫ < F.f w (2,F.foot w x) := by
  by_cases hx : x ∈ F.S w
  · obtain ⟨⟨t,y⟩,ht,rfl⟩ := hx
    rw [inside,mem_setOf_eq,and_iff_right (F.mem w ht),F.u_X w ht,F.height_X,F.foot_X]
    have hm := (F.pre w).time.strictMono (F.pre w).positive y
    have h₀ : (-2:ℝ) ∈ times 2 := left_mem_Icc.mpr (by norm_num)
    have h₂ : (2:ℝ) ∈ times 2 := right_mem_Icc.mpr (by norm_num)
    exact and_congr (by simpa only [(F.pre w).start] using (hm.lt_iff_lt h₀ ht.1).symm)
      (hm.lt_iff_lt ht.1 h₂).symm
  · exact iff_of_false (fun h => hx h.1)
      (fun h => hx ((F.region w x).mpr ⟨h.1.le,h.2.le⟩))

theorem collar_inverse (hx : x ∈ collar w) : x ∈ F.inside w ∧ F.u (x,w) = ⟪x,w.val⟫ := by
  let t := ⟪x,w.val⟫
  have ht : t ∈ Ioo (-2:ℝ) (-1) := hx
  have hz : (t,F.foot w x) ∈ box 2 := ⟨⟨ht.1.le,ht.2.le.trans (by norm_num)⟩,trivial⟩
  have he : F.X w (t,F.foot w x) = x := by
    change euclideanOperator _ (point _ (F.f w (t,F.foot w x))) = _
    rw [F.flat w t ⟨ht.1.le,ht.2.le⟩]
    change euclideanOperator _ (point _ ⟪x,w.val⟫) = _
    rw [← F.height w x]
    exact EntireGraph.project (F.orthogonal w) x
  have hu : F.u (x,w) = t := by simpa only [he] using F.u_X w hz
  exact ⟨⟨he ▸ F.mem w hz,hu.symm ▸ (show t ∈ Ioo (-2:ℝ) 2 from
    ⟨ht.1,ht.2.trans (by norm_num)⟩)⟩,hu⟩

theorem level (hs : s ∈ times 2) :
    F.P w s = EntireGraph.P (F.Q w) (fun y => F.f w (s,y)) := by
  ext x
  constructor
  · rintro ⟨hx,he⟩
    refine ⟨F.foot w x,?_⟩
    have H := F.X_labels w hx
    rw [labels,he] at H
    exact H
  · rintro ⟨y,rfl⟩
    have hz : (s,y) ∈ box 2 := ⟨hs,trivial⟩
    exact ⟨F.mem w hz,F.u_X w hz⟩

theorem slice (hs : s ∈ times 2) : ContDiff ℝ ∞ (fun y => F.f w (s,y)) :=
  (F.pre w).smooth.comp_contDiff (contDiff_const.prodMk contDiff_id)
    (fun _ => ⟨Icc_subset_Icc_right (F.pre w).le_cap hs,trivial⟩)

theorem slope_eq (hs : s ∈ times 2) (y : Plane) :
    slope (F.f w) (s,y) = Sobolev.classicalGradient (fun z => F.f w (s,z)) y :=
  PiLp.ext ((F.pre w).spatial_regular.slope_apply hs y)

theorem chart (hs : s ∈ times 2) :
    ContDiff ℝ ∞ (fun y => F.X w (s,y)) ∧ ContDiff ℝ ∞ (F.foot w) ∧
    Function.LeftInverse (F.foot w) (fun y => F.X w (s,y)) ∧
    ∀ y v, fderiv ℝ (F.foot w) (F.X w (s,y)) (fderiv ℝ (fun z => F.X w (s,z)) y v) = v := by
  have hX : ContDiff ℝ ∞ (fun y => F.X w (s,y)) := EntireGraph.smooth (F.slice w hs) (F.Q w)
  have hY := EntireGraph.foot_smooth (F.Q w)
  refine ⟨hX,hY,fun y => F.foot_X w (s,y),fun y v => ?_⟩
  have hh := ((hY.differentiable (by simp) _).hasFDerivAt.comp y
    (hX.differentiable (by simp) _).hasFDerivAt).fderiv
  rw [show EntireGraph.foot (F.Q w) ∘ (fun z => F.X w (s,z)) = id from
    funext fun z => F.foot_X w (s,z),fderiv_id] at hh
  exact DFunLike.congr_fun hh.symm v

end Curvature.Initial.ForcedStrip.Phase
