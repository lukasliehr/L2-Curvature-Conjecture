import Curvature.Registration.WaveHit.Match
import Curvature.Wave.Background.Interval

/-!
# Comparing one normal line with a fixed graph

In `st:fd217-1:wave-hit`, the velocity and slope bounds put the
derivative of the height difference strictly below minus half the
lapse. Add half the lapse primitive and use strict decrease. This
gives the endpoint sign without differentiating at the faces.
-/

open Filter MeasureTheory Module Set IsManifold Manifold Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Registration.WaveHit.Patch

open Harmonic (X)
open Scalar (Target)
open Einstein (point spacePart)
open Sobolev (axis)

local notation "A" => 𝓘(ℝ,Target)

variable {E E' H H' M M' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace N] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {g : BilinearField I M} {g' : BilinearField I' M'} {t : M → ℝ} {t' : M' → ℝ}
    {ι : N → M} {ι' : N → M'} {F : ℝ × N → M} {F' : ℝ × N → M'}
    {a b s : ℝ} {x : N} {G : Target → Chart.Form Target} {χ : OpenPartialHomeomorph N X}
    (P : Patch I g t ι F G χ b) (Q : Patch I' g' t' ι' F' G χ b)

def gap (x : N) (s v : ℝ) : ℝ :=
  P.Y (F (v,x)) 0 - Q.f s (spatial P.Y (F (v,x)))

variable {u : ℝ}

theorem gap_continuous (hs : s ∈ Icc 0 b) (hu : u ≤ b)
    (hx : ∀ v ∈ Icc 0 u, F (v,x) ∈ P.W) :
    ContinuousOn (P.gap Q x s) (Icc 0 u) := by
  have hc := (P.path x).mono (Icc_subset_Icc_right hu)
  have ht := (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 4)).continuous.comp_continuousOn hc
  exact ht.sub ((Q.slope _ hs).1.continuousOn.comp
    (spaceProjection.continuous.comp_continuousOn hc)
    (fun v hv => (P.coordinates _ (hx v hv)).2.1))

private theorem margin {S : Target} (hS : ‖S - axis 0‖ ≤ 1/100)
    {d : X →L[ℝ] ℝ} (hd : ‖d‖ ≤ 1/100) :
    1/2 < S 0 - d (spaceProjection S) := by
  have ht := (PiLp.norm_apply_le (S - axis 0) 0).trans hS
  rw [Real.norm_eq_abs,PiLp.sub_apply,show (axis (0:Fin 4)) 0 = 1 by simp [axis],abs_le] at ht
  have hs := (SmallGraph.Bounds.space_le (S - axis 0)).trans hS
  rw [SmallGraph.Bounds.spatial_part_sub,SmallGraph.Bounds.spatial_part_axis,sub_zero] at hs
  have hh := (d.le_of_opNorm_le hd (spaceProjection S)).trans
    (mul_le_mul_of_nonneg_left hs (by norm_num))
  rw [Real.norm_eq_abs,abs_le] at hh
  linarith

theorem gap_derivative (hs : s ∈ Icc 0 b) {v : ℝ} (hv : v ∈ Ioo 0 b)
    (hx : F (v,x) ∈ P.W) :
    deriv (P.gap Q x s) v < -(lapse I g t (F (v,x))) / 2 := by
  obtain ⟨S,hS,hv'⟩ := P.velocity x v (Ioo_subset_Icc_self hv) hx
  have hd := hv'.hasDerivAt (Icc_mem_nhds hv.1 hv.2)
  have dt := (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 4)).hasFDerivAt.comp_hasDerivAt _ hd
  have dz := spaceProjection.hasFDerivAt.comp_hasDerivAt _ hd
  have hz := (P.coordinates _ hx).2.1
  have hh := ((Q.slope s hs).1.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  have hD := dt.sub (hh.hasFDerivAt.comp_hasDerivAt _ dz)
  have he : deriv (P.gap Q x s) v =
      (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 4)) ((-lapse I g t (F (v,x))) • S) -
        fderiv ℝ (Q.f s) (spatial P.Y (F (v,x))) (spaceProjection ((-lapse I g t (F (v,x))) • S)) :=
    hD.deriv
  rw [he,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have hb := margin hS ((Q.slope s hs).2 _ hz)
  have hn := mul_lt_mul_of_pos_left hb (P.lapse_pos (F (v,x)))
  change -lapse I g t (F (v,x)) * S 0 - _ < _
  linarith only [hn]

theorem gap_decreasing (hs : s ∈ Icc 0 b) (hu : u ≤ b)
    (hx : ∀ v ∈ Icc 0 u, F (v,x) ∈ P.W) :
    StrictAntiOn (P.gap Q x s) (Icc 0 u) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (P.gap_continuous Q hs hu hx)
  rw [interior_Icc]
  intro v hv
  exact (P.gap_derivative Q hs ⟨hv.1,hv.2.trans_le hu⟩ (hx v (Ioo_subset_Icc_self hv))).trans
    (by linarith [P.lapse_pos (F (v,x))])

theorem gap_end (hs : s ∈ Icc 0 b) (hx : ∀ v ∈ Icc 0 b, F (v,x) ∈ P.W)
    (hi : 4*s < ∫ v in Icc (0:ℝ) b, lapse I g t (F (v,x))) : P.gap Q x s b < 0 := by
  let m := fun v => lapse I g t (F (v,x))
  let u := fun v => (P.gap Q x s v) + (1/2:ℝ) * ∫ r in (0:ℝ)..v, m r
  obtain ⟨hc,hd⟩ := Wave.continuous_primitive P.pos (P.lapse_cont x)
  have h : StrictAntiOn u (Icc 0 b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      ((P.gap_continuous Q hs le_rfl hx).add (continuousOn_const.mul hc.continuousOn)) ?_
    rw [interior_Icc]
    intro v hv
    have hh := P.gap_derivative Q hs hv (hx v (Ioo_subset_Icc_self hv))
    have hg : deriv (P.gap Q x s) v < 0 := by linarith [P.lapse_pos (F (v,x))]
    have h₁ := (differentiableAt_of_deriv_ne_zero hg.ne).hasDerivAt
    have h₂ := (hd _ (Ioo_subset_Icc_self hv)).hasDerivAt (Icc_mem_nhds hv.1 hv.2)
    have h₃ : deriv u v = deriv (P.gap Q x s) v + (1/2:ℝ) * m v :=
      (h₁.add (h₂.const_mul (1/2:ℝ))).deriv
    rw [h₃]
    unfold m
    linarith
  have hh := h (left_mem_Icc.mpr P.pos.le) (right_mem_Icc.mpr P.pos.le) P.pos
  dsimp only [u] at hh
  rw [intervalIntegral.integral_same,(Wave.interval_bounds P.pos.le m).2.1] at hh
  have hm := hx 0 (left_mem_Icc.mpr P.pos.le)
  have h₀ : P.gap Q x s 0 ≤ 2*s := by
    unfold gap
    linarith [P.time_upper hm,(Q.height _ (P.coordinates _ hm).2.1).2.2.2 s hs]
  unfold m at hh
  linarith only [hi,hh,h₀]

end Curvature.Registration.WaveHit.Patch
