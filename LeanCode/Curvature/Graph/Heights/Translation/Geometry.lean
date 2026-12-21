import Curvature.Graph.Heights.Basic
import Curvature.Analysis.GlobalInverse

/-!
# Moving a label by a local translation

For `st:fd030-3:heights` use a smooth compact bump inside the
chosen working ball. The map and both spatial derivatives depend
affinely on the translation parameter on the entire model space.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph.Heights.Ball
open WaveAtlas (Layout Selection CollarParameters)
open Labels (Index label working)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} {S : Selection p E} {i : Index S}
    (P : Ball S i) {h x : X}

def bump : ContDiffBump P.x₀ := ⟨P.r/3,P.r/2,by linarith [P.pos],by linarith [P.pos]⟩

def η (x : X) := P.bump x

theorem smooth_η : ContDiff ℝ ∞ P.η := P.bump.contDiff

theorem compact_η : HasCompactSupport P.η := P.bump.hasCompactSupport

theorem support_η : tsupport P.η ⊆ P.O := by
  change tsupport P.bump ⊆ ball P.x₀ P.r
  rw [P.bump.tsupport_eq]
  exact closedBall_subset_ball (by change P.r/2 < P.r; linarith [P.pos])

theorem near_center : P.η =ᶠ[𝓝 P.x₀] 1 := P.bump.eventuallyEq_one

theorem η_center : P.η P.x₀ = 1 := P.near_center.eq_of_nhds

theorem abs_η (x : X) : ‖P.η x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (show 0 ≤ P.η x from P.bump.nonneg)]
  exact P.bump.le_one

def offset (h x : X) := P.η x • h

def move (h x : X) := x + P.η x • h

def linear (h x : X) := fderiv ℝ (P.move h) x

def secondMap (h x : X) := fderiv ℝ (P.linear h) x

theorem smooth_offset (h : X) : ContDiff ℝ ∞ (P.offset h) := P.smooth_η.smul contDiff_const

theorem smooth_move : ContDiff ℝ ∞ (fun z : X × X => P.move z.1 z.2) :=
  contDiff_snd.add ((P.smooth_η.comp contDiff_snd).smul contDiff_fst)

theorem move_smooth (h : X) : ContDiff ℝ ∞ (P.move h) := contDiff_id.add (P.smooth_offset h)

theorem offset_deriv (h x : X) :
    fderiv ℝ (P.offset h) x = (fderiv ℝ P.η x).smulRight h :=
  ((P.smooth_η.differentiable (by simp) x).hasFDerivAt.smul_const h).fderiv

theorem linear_eq (h x : X) :
    P.linear h x = ContinuousLinearMap.id ℝ X + (fderiv ℝ P.η x).smulRight h :=
  ((hasFDerivAt_id x).add
    ((P.smooth_η.differentiable (by simp) x).hasFDerivAt.smul_const h)).fderiv

theorem linear_formula (h x v : X) : P.linear h x v = v + fderiv ℝ P.η x v • h := by
  rw [P.linear_eq]
  rfl

theorem derivative_smooth : ContDiff ℝ ∞ (fderiv ℝ P.η) :=
  P.smooth_η.fderiv_right (by simp)

theorem smooth_linear : ContDiff ℝ ∞ (fun z : X × X => P.linear z.1 z.2) := by
  simp_rw [P.linear_eq]
  exact contDiff_const.add ((P.derivative_smooth.comp contDiff_snd).smulRight contDiff_fst)

theorem second_eq (h x : X) :
    P.secondMap h x = ((ContinuousLinearMap.smulRightL ℝ X X).flip h).comp
      (fderiv ℝ (fderiv ℝ P.η) x) := by
  let L := (ContinuousLinearMap.smulRightL ℝ X X).flip h
  have he : P.linear h = fun y => ContinuousLinearMap.id ℝ X + (L ∘ fderiv ℝ P.η) y :=
    funext (P.linear_eq h)
  rw [secondMap,he]
  exact ((L.hasFDerivAt.comp x (P.derivative_smooth.differentiable (by simp) x).hasFDerivAt
    ).const_add _).fderiv

theorem second_formula (h x v w : X) :
    P.secondMap h x v w = fderiv ℝ (fderiv ℝ P.η) x v w • h := by
  rw [P.second_eq]
  rfl

theorem smooth_secondMap : ContDiff ℝ ∞ (fun z : X × X => P.secondMap z.1 z.2) := by
  simp_rw [P.second_eq]
  exact ((ContinuousLinearMap.smulRightL ℝ X X).flip.contDiff.comp contDiff_fst).clm_comp
    ((P.derivative_smooth.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).comp contDiff_snd)

theorem secondMap_symmetric (h x v w : X) :
    P.secondMap h x v w = P.secondMap h x w v :=
  ((P.move_smooth h).contDiffAt (x := x)).isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) v w

theorem move_center (h : X) : P.move h P.x₀ = P.x₀ + h := by rw [move,η_center,one_smul]

theorem move_zero (x : X) : P.move 0 x = x := by rw [move,smul_zero,add_zero]

theorem linear_zero (x : X) : P.linear 0 x = ContinuousLinearMap.id ℝ X := by
  ext1 v
  rw [P.linear_formula,smul_zero,add_zero]
  rfl

theorem second_zero (x : X) : P.secondMap 0 x = 0 := by
  ext v w
  rw [P.second_formula,smul_zero]
  rfl

theorem move_off (h : X) (hx : x ∉ tsupport P.η) : P.move h x = x := by
  rw [move,image_eq_zero_of_notMem_tsupport hx,zero_smul,add_zero]

theorem move_germ (h : X) (hx : x ∉ tsupport P.η) : P.move h =ᶠ[𝓝 x] id :=
  ((isClosed_tsupport P.η).isOpen_compl.eventually_mem hx).mono fun _ hy => P.move_off h hy

theorem linear_off (h : X) (hx : x ∉ tsupport P.η) :
    P.linear h x = ContinuousLinearMap.id ℝ X :=
  (P.move_germ h hx).fderiv_eq.trans fderiv_id

theorem second_off (h : X) (hx : x ∉ tsupport P.η) : P.secondMap h x = 0 := by
  have he : P.linear h =ᶠ[𝓝 x] fun _ => ContinuousLinearMap.id ℝ X :=
    ((isClosed_tsupport P.η).isOpen_compl.eventually_mem hx).mono fun _ hy => P.linear_off h hy
  exact he.fderiv_eq.trans (fderiv_const_apply _)

end Curvature.Graph.Heights.Ball
