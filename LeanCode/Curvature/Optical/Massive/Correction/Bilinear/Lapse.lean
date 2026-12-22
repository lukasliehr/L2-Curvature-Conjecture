import Curvature.Optical.Massive.Correction.Bilinear.Read
import Curvature.Optical.Massive.Setting
import Curvature.Optical.Massive.Leaf
import Curvature.Optical.Massive.Arrays
import Curvature.Optical.Massive.EnergyProduct.Bulk
import Curvature.Optical.CutTrace.Frame
import Curvature.Initial.EntireGraph.Basic

/-!
# Scalar multiplication by the lapse on a small face

The two square-root factors from the frame and the density give
the factor two in the spatial derivative bound. All estimates are
uniform on the closed interval, including both caps.
-/

open Filter MeasureTheory Set Module Manifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold Real
noncomputable section

namespace Curvature.Optical.Massive.Correction.Bilinear

open Sharp (X time slab Cutoff)
open Heat.Parameter (Time)
open Sobolev (classicalGradient Gradient HasWeakGradient axis hasWeakDeriv_of_contDiffOn)
open EnergyProduct (restrict)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s C₀ h η : ℝ} (F : Face C₀ h η s E M) (hc : h + η ≤ (2*C₀)⁻¹)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def n (t : Time s) (x : X) := F.n (t,x)
def dn (t : Time s) := classicalGradient (n F t)

theorem n_smooth (t : Time s) : ContDiff ℝ ∞ (n F t) :=
  CutTrace.smooth_slice F.n_smooth t.property

theorem n_le {z : ℝ × X} (hz : z ∈ ClosedData.cylinder 0 s X) : ‖F.n z‖ ≤ C₀ := by
  rw [Real.norm_of_nonneg (F.P.n_pos (F.on_face hz)).le]
  exact (F.lapse _ hz).2

theorem n_norm (t : Time s) : eLpNorm (n F t) ⊤ volume ≤ ENNReal.ofReal C₀ :=
  eLpNormEssSup_le_of_ae_bound (.of_forall fun x => n_le F (z := (t,x)) (ClosedData.mem t.property))

include hc

theorem dn_point (t : Time s) (x : X) :
    ‖dn F t x‖ ≤ √2 * ‖F.list (Hodge.Geometry.dP F.n) (t,x)‖ := by
  let P := (F.family hc).slice t
  let v := F.list (Hodge.Geometry.dP F.n) (t,x)
  rw [dn,Initial.EntireGraph.norm_gradient]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  let c : X := WithLp.toLp 2 fun i => P.g x u (P.e x i)
  have hc' : ‖c‖ ≤ √2 * ‖u‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq,mul_pow,Real.sq_sqrt (by norm_num)]
    refine le_trans ?_ (P.bounds_two x u).2
    exact ((Finset.sum_congr rfl fun i _ =>
      congrArg (· ^ (2:ℕ)) ((P.orthogonal x).coord u i)).trans ((P.orthogonal x).squared u).symm).le
  have he : fderiv ℝ (n F t) x u = ⟪read v,c⟫_ℝ := by
    conv_lhs => rw [CutTrace.frameExpansion F.toSetting (z := (t,x)) (ClosedData.mem t.property) u]
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul]
    dsimp only [v]
    rw [read_list,CutTrace.first,Hodge.Geometry.dP,BroadFace.Chart.dP_apply]
    rfl
  rw [he,Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hc' (norm_nonneg _)).trans_eq
    (by rw [norm_read]; change ‖v‖ * _ = √2 * ‖v‖ * ‖u‖; ring))

theorem dn_norm (t : Time s) :
    eLpNorm (dn F t) 2 volume ≤ ENNReal.ofReal (2*(C₀*η)) := by
  let P := (F.family hc).slice t
  let v (x : X) := F.list (Hodge.Geometry.dP F.n) (t,x)
  have hv : eLpNorm v 2 P.plane.μ ≤ ENNReal.ofReal (C₀*η) := by
    change eLpNorm v 2 (atTime F.toSetting t).area ≤ _
    rw [atTime_area]
    exact (le_iSup₂_of_le t.val t.property le_rfl).trans F.differential
  have ht := (Sharp.Frame.leaf_two P.plane v).2.trans (mul_le_mul_right hv _)
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall (dn_point F hc t)) 2).trans
    ((mul_le_mul_right ht _).trans_eq ?_)
  rw [← mul_assoc,← ENNReal.ofReal_mul (Real.sqrt_nonneg _),Real.mul_self_sqrt (by norm_num),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]

theorem dn_mem (t : Time s) : MemLp (dn F t) 2 volume := by
  refine ⟨Continuous.aestronglyMeasurable ?_,(dn_norm F hc t).trans_lt ENNReal.ofReal_lt_top⟩
  have hh := (n_smooth F t).continuous_fderiv (by simp)
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => hh.clm_apply (continuous_const (y := axis i)))

omit hc in
theorem dn_weak (t : Time s) : HasWeakGradient ⊤ (n F t) (dn F t) := by
  have hs : ContDiffOn ℝ 1 (n F t) (⊤ : TopologicalSpace.Opens X) :=
    ((n_smooth F t).of_le (by simp)).contDiffOn
  exact ⟨(hasWeakDeriv_of_contDiffOn hs (axis 0)).source,
    fun j => hasWeakDeriv_of_contDiffOn hs (axis j)⟩

theorem n_size (t : Time s) :
    Multiplier.size (n F t) (dn F t) ≤ ENNReal.ofReal (3*C₀) := by
  have h₀ := zero_lt_one.trans_le F.one
  have hη := (F.slices t).size.2
  rw [Multiplier.size]
  refine (add_le_add (n_norm F t) (dn_norm F hc t)).trans ?_
  rw [← ENNReal.ofReal_add h₀.le (mul_nonneg (by norm_num) (mul_nonneg h₀.le (F.slices t).size.1))]
  exact ENNReal.ofReal_le_ofReal (by linarith [mul_le_of_le_one_right h₀.le hη])

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (C : Cutoff) {f : ℝ × X → V}

theorem lapse_product (hf : MemLp f 2 (slab s)) :
    MemLp (fun z => F.n z • f z) 2 (slab s) ∧
    eLpNorm (fun z => F.n z • f z) 2 (slab s) ≤ ENNReal.ofReal C₀ * eLpNorm f 2 (slab s) ∧
    Xq C .two (restrict s (fun z => F.n z • f z)) ≤
      ENNReal.ofReal Multiplier.cost * ENNReal.ofReal (3*C₀) * Xq C .two (restrict s f) := by
  have hF : AEStronglyMeasurable F.n (slab s) := by
    rw [Sharp.slab_closed]
    exact F.n_smooth.continuousOn.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have hle : ∀ᵐ z ∂slab s, ‖F.n z • f z‖ ≤ C₀ * ‖f z‖ := by
    rw [Sharp.slab_closed]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z hz
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (n_le F hz) (norm_nonneg _)
  refine ⟨hf.of_le_mul (hF.smul hf.1) hle,eLpNorm_le_mul_eLpNorm_of_ae_le_mul hle 2,?_⟩
  have hm (t : Time s) : MemLp (n F t) ⊤ volume :=
    ⟨(n_smooth F t).continuous.aestronglyMeasurable,(n_norm F t).trans_lt ENNReal.ofReal_lt_top⟩
  have hmj : Continuous (restrict s F.n) := F.n_smooth.continuousOn.comp_continuous
    (f := fun z : Time s × X => (z.1.val,z.2))
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun z => ClosedData.mem z.1.property)
  let L := ContinuousLinearMap.id ℝ V
  have hu := EnergyProduct.admissible hf.1 (EnergySpace.slice_ae hf)
  have hh := Arrays.bulk_map_Xq C L hmj.aestronglyMeasurable hm hu.joint hu.required
    (dn_mem F hc) (dn_weak F) (n_size F hc)
  have hi : ‖L‖ₑ ≤ 1 := by
    rw [← ofReal_norm,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ContinuousLinearMap.norm_id_le
  exact hh.trans (mul_le_mul_left (mul_le_mul_left (mul_le_of_le_one_right zero_le hi) _) _)

end Curvature.Optical.Massive.Correction.Bilinear
