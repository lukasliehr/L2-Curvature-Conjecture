import Curvature.Registration.Prefix.GraphSobolev.Array
import Curvature.Registration.Family.Cylinder.Basic
import Curvature.SpatialCap.Setting.Norms

/-!
# Finiteness of the full graph input

Lemma 130.14 (jet:trace). Work on the larger graph when bounding
the compact closure of the integration ball. No uniform bound on the
particular fields or their derivatives is used here. The uniform
Sobolev estimate for the value is `Family.Base.graph_sobolev`.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Model)
open Extension.Classical (Choices Setup)
open ScalarRegion (arrayLength)
open Family.Energy (graphForm)
local notation "L" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)

namespace Family.Base
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A) {ι : Type*} [Fintype ι] (z : ι → I.cap.R.M → ℝ)
    {x : X}

theorem graph_total : I.cut.graphVolume univ < ⊤ := by
  have H := GraphSobolev.volume_bound (F := F)
    (fun _ hx => I.graph_symm hx) (fun _ hx => I.graph_comparable hx)
  rw [show ball (0:X) F.RU = I.cut.B from rfl,I.graph_volume_eq] at H
  refine (H univ).trans_lt ?_
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

theorem graph_normal_bound (hx : x ∈ I.cut.B) :
    ‖I.cut.T₀ x‖ ≤ max (2*F.Λ) (F.C₀ * (2*F.Λ)) := by
  let p := I.cut.graph x
  let T := I.cut.T₀ x
  have hs : p ∈ SpatialCap.slab := I.cut_sub (I.cut.graph_sub hx)
  have hh : I.cap.R.coordMetric p T (I.cap.R.coordT p) < 0 := I.cut.graph_future x hx
  have ht := I.cap.R.coord_future hs hh
  have hu : I.cap.R.coordMetric p T T = -1 := I.cut.graph_unit x hx
  have hc : ScalarRegion.causal (I.cap.R.coordMetric p) (I.cap.R.coordT p) T :=
    ⟨fun h => ht.ne' (congrArg Prod.fst h),hu.trans_le (by norm_num),hh⟩
  have hv : -I.cap.R.coordMetric p (I.cap.R.coordT p) T ≤ F.Λ := I.cut.tilt_le x hx
  rw [I.cap.R.coordT_pair hs,neg_mul,neg_neg] at hv
  have hn : 1/2 ≤ I.cap.R.n (I.cap.R.Y p) := I.cap.B.bounds.lapse _
  have he : T.1 ≤ 2*F.Λ := by nlinarith only [hv,mul_le_mul_of_nonneg_right hn ht.le]
  change ‖T‖ ≤ _
  rw [Prod.norm_def,Real.norm_of_nonneg ht.le]
  exact max_le_max he ((I.G.coordinate_speed hs hc).trans
    (mul_le_mul_of_nonneg_left he F.C₀_pos.le))

theorem closed_graph : IsCompact (I.cut.graph '' closedBall (0:X) F.RU) ∧
    I.cut.graph '' closedBall (0:X) F.RU ⊆ SpatialCap.slab := by
  have hs : closedBall (0:X) F.RU ⊆ ball 0 F.R₂ :=
    closedBall_subset_ball (F.outer.trans F.margin)
  refine ⟨(isCompact_closedBall _ _).image_of_continuousOn
    ((I.G.height_smooth.continuousOn.prodMk continuousOn_id).mono hs),?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact I.G.domain_sub (I.G.graph_mem (mem_ball_zero_iff.mp (hs hy)))

theorem graph_μU : (Family.region I.cap.B I.G I.size).μU = I.cut.graphVolume := by
  let R := Family.region I.cap.B I.G I.size
  change ((volume.restrict (ball (0:X) F.RV)).withDensity
    (fun x => ENNReal.ofReal (R.density x))).restrict (ball (0:X) F.RU) = _
  rw [restrict_withDensity measurableSet_ball,
    Measure.restrict_restrict_of_subset (ball_subset_ball F.outer.le)]
  rfl

variable (hz : ∀ i, SmoothScalar L (z i))
include hz

omit [Fintype ι] in
theorem transverse_bound (i : ι) :
    ∃ C : ℝ, ∀ x ∈ I.cut.B, ‖mvfderiv L (z i) (I.graphPoint x) (I.graphUnit x)‖ ≤ C := by
  let R := I.cap.R
  let V := SpatialCap.slab
  let D := fderivWithin ℝ (z i ∘ R.Y) V
  have hc : ContDiffOn ℝ ∞ (z i ∘ R.Y) V :=
    contMDiffOn_iff_contDiffOn.mp ((Coarea.scalar_contMDiff (hz i)).comp_contMDiffOn R.Y_smooth)
  have hd : ContinuousOn D V := hc.continuousOn_fderivWithin SpatialCap.slab_unique (by simp)
  obtain ⟨C,hC⟩ := I.closed_graph.1.exists_bound_of_continuousOn (hd.mono I.closed_graph.2)
  refine ⟨C * max (2*F.Λ) (F.C₀ * (2*F.Λ)),?_⟩
  intro x hx
  let y := I.cut.graph x
  have hy : y ∈ V := I.cut_sub (I.cut.graph_sub hx)
  have hh := mfderiv_comp_mfderivWithin y ((hz i).mdifferentiable (R.Y y))
    ((R.Y_smooth _ hy).mdifferentiableWithinAt (by simp)) (SpatialCap.slab_unique _ hy).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at hh
  have h : D y (I.cut.T₀ x) = mvfderiv L (z i) (I.graphPoint x) (I.graphUnit x) := by
    refine (DFunLike.congr_fun hh _).trans ?_
    exact congrArg (mvfderiv L (z i) (R.Y y))
      (DFunLike.congr_fun (R.frame_eq_mfderivWithin_Y hy).symm _)
  have hb := hC y ⟨x,ball_subset_closedBall hx,rfl⟩
  rw [← h]
  exact ((D y).le_opNorm _).trans (mul_le_mul hb (I.graph_normal_bound hx)
    (norm_nonneg _) ((norm_nonneg _).trans hb))

theorem graphH1_le :
    (Family.region I.cap.B I.G I.size).graphH1
      (fun p : Bel.ChartPoint =>
        (WithLp.toLp 2 fun i => z i (I.cap.R.Y p) : EuclideanSpace ℝ ι)) ≤ I.inputNorm z := by
  have H := I.graph_size z hz
  rw [SpatialCap.Region.graphH1,I.graph_μU]
  rw [ScalarRegion.MetricNorm.size,I.graph_volume_eq] at H
  exact H.trans_le le_self_add

theorem transverse_finite :
    ScalarRegion.Energy.rootSize I.cut.graphVolume (fun x => ∑ i,
      (mvfderiv L (z i) (I.graphPoint x) (I.graphUnit x)) ^ 2) < ⊤ := by
  choose C hC using I.transverse_bound z hz
  have h : ∀ᵐ x ∂I.cut.graphVolume,
      ‖√(∑ i, (mvfderiv L (z i) (I.graphPoint x) (I.graphUnit x)) ^ 2)‖ ≤ √(∑ i, C i ^ 2) := by
    filter_upwards [I.graph_sobolev_ae] with x hx
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    have hi := pow_le_pow_left₀ (norm_nonneg _) (hC i x hx) 2
    rwa [Real.norm_eq_abs,sq_abs] at hi
  refine (eLpNorm_le_of_ae_bound (p := 2) h).trans_lt (ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top)
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) I.graph_total.ne

theorem input_finite : I.inputNorm z < ⊤ := by
  have hh := (I.graph_estimate z hz).1
  rw [I.graph_size z hz] at hh
  exact ENNReal.add_lt_top.mpr ⟨hh,I.transverse_finite z hz⟩

end Family.Base
end Curvature.Registration
