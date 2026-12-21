import Curvature.Registration.WaveHit.Terminal

/-!
# Backward reach of the target normal segment

In the time of the reversed slab, start at a point of radius less than
two. The existing ball-flow continuation keeps its normal line inside
the coordinate section up to the cap. This proves the compact margin
needed in `st:fd217-1:wave-hit`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Registration.WaveHit
open Harmonic (X)
open Scalar (Target)
open Einstein (point spacePart)
open SmallGraph (cylinder)
open Temporal (Leaf inclusion)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,Target)
local notation "B" => 𝓘(ℝ,Temporal.Model)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] {a b : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {h : Physical I g J t F 0 b γ} {G : Target → Chart.Form Target}
    {χ : OpenPartialHomeomorph N X}

namespace SlabChart
variable (U : SlabChart h G a χ)

theorem ballSection : BallSection t (spatial U.Y) U.D 0 b (fun _ => 3) := by
  have hm : ballDomain 0 b (fun _ => 3) ⊆ strip b :=
    fun _ hz => ⟨hz.1,mem_ball_zero_iff.mpr hz.2⟩
  refine ⟨U.D_continuous.mono hm,fun s hs z hz =>
    (U.D_spec (hm (show (s,z) ∈ ballDomain 0 b (fun _ => 3) from ⟨hs,hz⟩))).2,?_⟩
  intro s hs z hz
  have hp := (U.D_spec (show (s,z) ∈ strip b from ⟨hs,mem_ball_zero_iff.mpr hz⟩)).1
  exact ⟨U.W,U.isOpen.mem_nhds hp,U.coords_inj⟩

theorem speed {p : M} (hp : p ∈ U.W) :
    ‖(mvfderiv I (spatial U.Y) p (normalVelocity I g t p) : X)‖ ≤ 1/100 := by
  have H := (SmallGraph.Bounds.space_le _).trans (U.normal_bound hp)
  rw [SmallGraph.Bounds.spatial_part_sub,SmallGraph.Bounds.spatial_part_axis,sub_zero] at H
  rw [spatial_deriv U.smooth,normalVelocity,map_smul,map_smul,norm_smul,
    Real.norm_of_nonneg (h.space.slab.lapse_pos p).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (U.lapse p)).trans H

theorem reach (hb : b ≤ 1) {s : ℝ} (hs : s ∈ Icc 0 b) {z : X} (hz : ‖z‖ < 2) :
    ∃ y, F (s,y) = U.D (s,z) ∧
      ∀ v ∈ Icc s b, F (v,y) ∈ U.W ∧ ‖spatial U.Y (F (v,y))‖ < 5/2 := by
  let c : J := ⟨s,h.interval.ge hs⟩
  have hz' : z ∈ Metric.ball (0:X) 3 := mem_ball_zero_iff.mpr (by linarith)
  have hc : t (U.D (s,z)) = s := U.sectionOn.time _ ⟨hs,hz'⟩
  obtain ⟨y,hy⟩ := (h.slice c).surjective (⟨U.D (s,z),hc⟩ : Leaf J t c)
  have he : F (s,y) = U.D (s,z) := congrArg Subtype.val hy
  refine ⟨y,he,fun v hv => ?_⟩
  have hv' : v ∈ Icc 0 b := ⟨hs.1.trans hv.1,hv.2⟩
  have hsub := uIcc_subset_Icc hs hv'
  have hJ := hsub.trans h.interval.ge
  have hd := (spatial_smooth U.smooth).mdifferentiable (by simp)
  have margin (r : ℝ) (hr : r ∈ uIcc s v) : ‖z‖ + 1/100*|r-s| < 5/2 := by
    rw [uIcc_of_le hv.1] at hr
    rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]
    linarith [hs.1,hr.2,hv.2]
  have hh := U.ballSection.trajectory hs hv' (x₀ := z) (by linarith : ‖z‖ < 3)
    continuousOn_const ((h.param.orbit y).path.continuousOn.mono hJ)
    (fun r hr => h.param.level _ (hJ hr) y) he
    (fun r hr => (h.coordinate_velocity hd y (hJ hr)).mono hJ)
    (L := 1/100) (fun r hr hr' hq => by
      have hw := (U.D_spec (show (r,spatial U.Y (F (r,y))) ∈ strip b from
        ⟨hsub hr,mem_ball_zero_iff.mpr hr'⟩)).1
      rw [hq] at hw
      exact U.speed hw)
    (fun r hr => (margin _ hr).trans (by norm_num))
  have hm := (U.D_spec (show (v,spatial U.Y (F (v,y))) ∈ strip b from
    ⟨hv',mem_ball_zero_iff.mpr hh.1⟩)).1
  rw [hh.2.1] at hm
  exact ⟨hm,by linarith [margin v right_mem_uIcc,hh.2.2,norm_le_norm_sub_add (spatial U.Y (F (v,y))) z]⟩

end SlabChart
end Curvature.Registration.WaveHit
