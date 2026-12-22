import Curvature.Optical.Lapse.Leaf.Slab

/-!
# Smoothness of the connection entries up to the caps

For `st:fd109-1:lapse-leaf`. The connection, the curvature and the connection entries of the
provisional data are smooth on the closed slab. The entries are the metric pairings with the frame,
and the rows of the connection matrices are skew for the Lorentz signs.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.Lapse.Data

open AngularGeometry (LocalMetric Patch)
open AngularGeometry.NormalSlab (side_dense)
open Bel (ChartPoint ChartSpace ChartSmooth)
open Chart (Form Lin)
open Connection (sign)
open Harmonic (X)

variable {s Λ η : ℝ} (B : Data s Λ η) {z : ChartPoint} {Y Z : ChartPoint → ChartPoint}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ChartPoint → F}

section Regular

theorem regular (hf : ChartSmooth (slab s) f) : ContDiffOn ℝ ∞ f (slab s) := fun z hz => by
  obtain ⟨g,D,ho,hzD,hg,he⟩ := hf z hz
  exact ((hg.contDiffAt (ho.mem_nhds hzD)).contDiffWithinAt).congr_of_eventuallyEq_of_mem
    (by filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hzD)]
        with y hy hy' using (he ⟨hy,hy'⟩).symm) hz

theorem e_smooth (i : Fin 4) : ContDiffOn ℝ ∞ (B.e i) (slab s) := regular (B.smooth_e i)

theorem metric_smooth : ContDiffOn ℝ ∞ B.metric (slab s) :=
  ClosedData.productForm_smooth (regular B.smooth_n) (regular B.smooth_g)

theorem metric_symm (hz : z ∈ slab s) (u v : ChartPoint) : B.metric z u v = B.metric z v u := by
  rw [Fields.metric_apply,Fields.metric_apply,B.symmetric z hz]
  ring

theorem metric_invertible (hz : z ∈ slab s) : (B.metric z).IsInvertible :=
  ClosedData.productForm_invertible (B.n_pos hz) (B.positive hz)

/-- The metric of the data as a local metric on the closed slab. The angle is a dummy. -/
def localMetric : LocalMetric ChartPoint ℝ where
  S := slab s
  U := univ
  Ξ := univ
  unique := B.unique
  dense := side_dense B.times X
  openU := isOpen_univ
  openΞ := isOpen_univ
  g := B.metric
  smooth_g := B.metric_smooth.mono inter_subset_left
  symm := fun _ hz => B.metric_symm hz.1
  invertible := fun _ hz => B.metric_invertible hz.1

theorem mem_K : z ∈ B.localMetric.toPatch.K ↔ z ∈ slab s := ⟨fun h => h.1,fun h => ⟨h,mem_univ _⟩⟩

theorem mem_R (hz : z ∈ slab s) : (z,(0:ℝ)) ∈ B.localMetric.R := ⟨⟨hz,mem_univ _⟩,mem_univ _⟩

theorem lift (hf : ContDiffOn ℝ ∞ f (slab s)) : B.localMetric.Smooth (fun q => f q.1) :=
  .lift (hf.mono inter_subset_left)

theorem Γ_smooth : ContDiffOn ℝ ∞ B.Γ (slab s) := fun z hz =>
  (B.localMetric.smooth_Γ z ⟨hz,mem_univ _⟩).mono fun _ hy => ⟨hy,mem_univ _⟩

theorem curvature_smooth : ContDiffOn ℝ ∞ B.curvature (slab s) := fun z hz =>
  (B.localMetric.smooth_Rop z ⟨hz,mem_univ _⟩).mono fun _ hy => ⟨hy,mem_univ _⟩

theorem derivative_smooth (hY : ContDiffOn ℝ ∞ Y (slab s)) :
    ContDiffOn ℝ ∞ (B.derivative Y) (slab s) := by
  let L : Lin (Lin ChartPoint (Lin ChartPoint ChartPoint)) (Lin ChartPoint (Lin ChartPoint ChartPoint)) :=
    (ContinuousLinearMap.flipₗᵢ ℝ ChartPoint ChartPoint ChartPoint).toContinuousLinearEquiv.toContinuousLinearMap
  exact (hY.fderivWithin B.unique (by simp)).add
    ((L.contDiff.comp_contDiffOn B.Γ_smooth).clm_apply hY)

end Regular

section Entries

theorem repr_eq (hz : z ∈ slab s) (v : ChartPoint) (i : Fin 4) :
    (B.frame z).repr v i = sign i * B.metric z v (B.e i z) := by
  conv_rhs => rw [← (B.frame z).sum_repr v]
  have h (j : Fin 4) : B.metric z (B.frame z j) (B.e i z) = if j = i then sign i else 0 := by
    refine (B.ortho z hz j i).trans ?_
    by_cases hj : j = i
    · rw [if_pos hj,if_pos hj,hj]
      rfl
    · rw [if_neg hj,if_neg hj]
  simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul,h,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [mul_comm (((B.frame z).repr v) i),← mul_assoc,Connection.sign_mul,one_mul]

/-- The connection entries are the pairings with the frame. -/
theorem Aform_eq (hz : z ∈ slab s) (v : ChartPoint) (i j : Fin 4) :
    B.Aform z v i j = sign i * B.metric z (B.derivative (B.e j) z v) (B.e i z) :=
  B.repr_eq hz _ i

theorem frame_pair (hz : z ∈ slab s) (i j : Fin 4) :
    B.metric z (B.e i z) (B.e j z) = if i = j then sign i else 0 := B.ortho z hz i j

/-- The pairing of the derivative of a frame vector with another one is skew. -/
theorem pair_skew (hz : z ∈ slab s) (v : ChartPoint) (i j : Fin 4) :
    B.metric z (B.derivative (B.e i) z v) (B.e j z) =
      -B.metric z (B.derivative (B.e j) z v) (B.e i z) := by
  have h := LocalMetric.compatible (P := B.localMetric) (B.lift (B.e_smooth i))
    (B.lift (B.e_smooth j)) (B.mem_R hz) v
  have hc : B.localMetric.D (fun q => B.metric q.1 (B.e i q.1) (B.e j q.1)) (z,0) = 0 := by
    refine (Patch.D_congr (f' := fun _ => if i = j then sign i else 0) (fun q hq => ?_)
      (B.mem_R hz)).trans (Patch.D_const _ _)
    exact B.frame_pair hq.1.1 i j
  change B.localMetric.D (fun q => B.metric q.1 (B.e i q.1) (B.e j q.1)) (z,0) v =
    B.metric z (B.derivative (B.e i) z v) (B.e j z) +
      B.metric z (B.e i z) (B.derivative (B.e j) z v) at h
  rw [hc,zero_apply,B.metric_symm hz (B.e i z)] at h
  linarith only [h]

theorem Aform_skew (hz : z ∈ slab s) (v : ChartPoint) (i j : Fin 4) :
    sign i * B.Aform z v i j = -(sign j * B.Aform z v j i) := by
  rw [B.Aform_eq hz,B.Aform_eq hz,← mul_assoc,← mul_assoc,Connection.sign_mul,Connection.sign_mul,
    one_mul,one_mul]
  exact B.pair_skew hz v j i

theorem Aform_smooth {v : ChartPoint → ChartPoint} (hv : ContDiffOn ℝ ∞ v (slab s)) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => B.Aform z (v z) i j) (slab s) := by
  have h : ContDiffOn ℝ ∞
      (fun z => sign i * B.metric z (B.derivative (B.e j) z (v z)) (B.e i z)) (slab s) :=
    contDiffOn_const.mul ((B.metric_smooth.clm_apply
      ((B.derivative_smooth (B.e_smooth j)).clm_apply hv)).clm_apply (B.e_smooth i))
  exact h.congr fun z hz => B.Aform_eq hz _ i j

theorem A_smooth (a i j : Fin 4) : ContDiffOn ℝ ∞ (fun z => B.A a z i j) (slab s) :=
  B.Aform_smooth (B.e_smooth a) i j

theorem R_smooth (i : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ContDiffOn ℝ ∞ (B.R i) (slab s) :=
  (B.metric_smooth.clm_apply (((B.curvature_smooth.clm_apply (B.e_smooth _)).clm_apply
    (B.e_smooth _)).clm_apply (B.e_smooth _))).clm_apply (B.e_smooth _)

variable {ι : Type*} {U : ι → ChartPoint → ℝ}

theorem d_smooth (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab s)) (i : Fin 3 × ι) :
    ContDiffOn ℝ ∞ (B.d U i) (slab s) :=
  ((hU i.2).fderivWithin B.unique (by simp)).clm_apply (B.e_smooth _)

end Entries
end Curvature.Optical.Lapse.Data
