import Curvature.Optical.PlaneEnergy.Mixed
import Curvature.Optical.PlaneEnergy.Connection
import Curvature.Optical.PlaneEnergy.Face
import Curvature.Initial.TensorLeaf.Frame

/-!
# First-energy bounds on a transported plane

Lemma `st:first-optical:fixed-ordinary:plane`. Read a screen tensor in a
smooth orthonormal frame of each section. The combined connection is
metric in all slots, so the ray estimates apply to tensors of any rank.
The constant depends only on the comparison of the section metrics.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.PlaneEnergy

open Sharp (X slab xt)
open Sharp.Frame (SlabField Smooth ListSpace)
open Planar (Base strip)
open Initial (TensorLeaf.e TensorLeaf.entries)

variable {K s t : ℝ} {r : ℕ} (H : PlaneEnergy K s) {F G : SlabField 0 r} {z : Base}

theorem insert_vector_add (u v : X) (W : Tensor X 0 (r+1)) :
    Tensor.insert 0 (u+v) W = Tensor.insert 0 u W + Tensor.insert 0 v W := by
  apply (Tensor.components Sharp.Frame.basis 0 r).injective
  funext ⟨I,J⟩
  simp only [map_add,Pi.add_apply,Tensor.insert_first,add_mul,Finset.sum_add_distrib]

theorem insert_vector_smul (c : ℝ) (v : X) (W : Tensor X 0 (r+1)) :
    Tensor.insert 0 (c • v) W = c • Tensor.insert 0 v W := by
  apply (Tensor.components Sharp.Frame.basis 0 r).injective
  funext ⟨I,J⟩
  simp only [map_smul,Pi.smul_apply,Tensor.insert_first,smul_eq_mul,Finset.mul_sum,mul_assoc]

/-- The components in the smooth orthonormal frame of the section. -/
def list (F : SlabField 0 r) (z : Base) : ListSpace r :=
  TensorLeaf.entries (H.P z.1) z.2 r (F z)

theorem list_pair (F G : SlabField 0 r) (z : Base) :
    ⟪H.list F z,H.list G z⟫_ℝ = H.pair F G z :=
  (Initial.TensorLeaf.entries_pair (H.P z.1) z.2 r (F z) (G z)).symm

theorem list_norm (F : SlabField 0 r) (z : Base) : ‖H.list F z‖ = H.length F z :=
  (Initial.TensorLeaf.entries_length (H.P z.1) z.2 r (F z)).symm

theorem pair_comm (F G : SlabField 0 r) (z : Base) : H.pair F G z = H.pair G F z := by
  rw [← H.list_pair,← H.list_pair,real_inner_comm]

theorem length_sq (F : SlabField 0 r) (z : Base) : H.length F z ^ 2 = H.pair F F z := by
  rw [← H.list_norm,← H.list_pair,real_inner_self_eq_norm_sq]

/-- All directional derivatives of the field, in the same frame. -/
def listDerivative (F : SlabField 0 r) : RaySup.Derivative (fun _ => ListSpace r) := fun z =>
  LinearMap.toContinuousLinearMap {
    toFun := fun v => H.list (H.cov F v) z
    map_add' := fun v w => by
      rw [list,list,list,← map_add]
      refine congrArg _ ?_
      simp only [cov,Prod.fst_add,Prod.snd_add,add_smul,insert_vector_add]
      abel
    map_smul' := fun c v => by
      rw [RingHom.id_apply,list,list,← map_smul]
      refine congrArg _ ?_
      simp only [cov,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,insert_vector_smul,smul_add,
        mul_smul] }

theorem listDerivative_apply (F : SlabField 0 r) (z v : Base) :
    H.listDerivative F z v = H.list (H.cov F v) z := rfl

/-- The scalar data required by the ray estimates. -/
theorem pairing (hf : Smooth s F) : RaySup.Pairing s (H.list F) (H.listDerivative F) := by
  constructor
  · simp only [H.list_norm,H.length_sq]
    exact (H.pair_smooth hf hf).of_le (by simp)
  · intro v w
    simp only [listDerivative_apply,H.list_pair]
    exact (H.pair_smooth (H.cov_smooth hf v) (H.cov_smooth hf w)).continuousOn
  · intro z hz v
    simp only [H.list_norm,H.length_sq,listDerivative_apply,H.list_pair]
    refine (H.pair_derivative hf hf hz v).trans ?_
    rw [H.pair_comm F,two_mul]

/-- The same sections and measures, now viewed with a Borel lapse. -/
def weighted : WeightedSlab K s :=
  ⟨H.time,H.P,H.metric,H.n,H.smooth.continuousOn.restrict.measurable,H.lapse⟩

theorem length_list (F : SlabField 0 r) : RaySup.length (H.list F) = H.length F :=
  funext (H.list_norm F)

theorem temporal_list (F : SlabField 0 r) :
    H.weighted.temporalL (H.listDerivative F) = H.length (H.DL F) := by
  funext z
  have h₀ : Tensor.insert 0 (0:X) (H.gradient F z) = 0 := by
    simpa using insert_vector_smul 0 (0:X) (H.gradient F z)
  rw [← H.list_norm,WeightedSlab.temporalL,listDerivative_apply,list,list,← map_smul]
  refine congrArg (fun U => ‖TensorLeaf.entries (H.P z.1) z.2 r U‖) ?_
  change (H.n z)⁻¹ • ((1:ℝ) • H.Dt F z + Tensor.insert 0 (0:X) (H.gradient F z)) = _
  rw [h₀,one_smul,add_zero]
  rfl

theorem gradient_sq (W : SlabField 0 (r+1)) (z : Base) :
    H.length W z ^ 2 = ∑ i, H.length (fun y => Tensor.insert 0 (TensorLeaf.e (H.P z.1) z.2 i)
      (W y)) z ^ 2 := by
  simp only [← H.list_norm,EuclideanSpace.norm_sq_eq]
  rw [← (Fin.consEquiv (fun _ : Fin (r+1) => Fin 2)).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
  refine congrArg (fun a : ℝ => ‖a‖^2) ?_
  exact (Tensor.insert_basis (TensorLeaf.e (H.P z.1) z.2) (W z) i Fin.elim0 w).symm

theorem spatial_list (F : SlabField 0 r) :
    RaySup.spatial H.weighted.sections (H.listDerivative F) = H.length (H.gradient F) := by
  funext z
  have ho : Observer.OrthoFrame (H.weighted.sections.γ z).toBilinForm
      (TensorLeaf.e (H.P z.1) z.2) := Initial.TensorLeaf.ortho (H.P z.1) z.2
  rw [RaySup.spatial,RaySup.spatialNorm_eq ho,← Real.sqrt_sq (show 0 ≤ H.length (H.gradient F) z
    from Real.sqrt_nonneg _),H.gradient_sq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  rw [← H.list_norm]
  change ‖H.list (H.cov F (0,_)) z‖^2 = _
  rw [list,cov,zero_smul,zero_add]
  rfl

theorem xt_mixed (hf : Smooth s F) (p : ℝ≥0∞) : xt s p ⊤ (H.length F) = H.mixed F p := by
  rw [RaySup.xt_eq H.time.1 (H.length_continuous hf)]
  refine congrArg (fun f => eLpNorm f p volume) (funext fun x => ?_)
  exact iSup_congr fun t => iSup_congr fun _ => Real.enorm_of_nonneg (Real.sqrt_nonneg _)

/-- A constant for both assertions, depending only on the metric comparison. -/
def firstCost (K : ℝ) := WeightedSlab.mixedCost K * (1 + WeightedSlab.mixedCost K)

theorem firstCost_pos (hK : 1 ≤ K) : 0 < firstCost K := by
  have := WeightedSlab.mixedCost_pos hK
  unfold firstCost
  positivity

theorem first_two (hf : Smooth s F) :
    H.mixed F 2 ≤ ENNReal.ofReal (firstCost K) * (H.cap F 2 + H.bulk (H.DL F) 2) := by
  have hK := (H.P 0).one_le
  have hp := WeightedSlab.mixedCost_pos hK
  have hc : 2*K ≤ firstCost K := (WeightedSlab.cost_le hK).1.trans
    (le_mul_of_one_le_right hp.le (le_add_of_nonneg_right hp.le))
  have h := ((H.pairing hf).bounds H.time.1).two
  have hi : eLpNorm (RaySup.initial (H.length F)) 2 volume ≤
      ENNReal.ofReal (2*K) * H.cap F 2 :=
    (H.weighted.area_norm 0 _ one_le_two).2.trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)
  have ht := H.weighted.temporal_norm (D := H.listDerivative F)
  rw [H.temporal_list] at ht
  rw [H.length_list,H.xt_mixed hf] at h
  have hs : ENNReal.ofReal s ^ (1/2:ℝ) ≤ 1 :=
    ENNReal.rpow_le_one (ENNReal.ofReal_le_one.mpr H.time.2) (by norm_num)
  refine (h.trans (add_le_add hi (mul_le_mul' hs ht))).trans ?_
  rw [one_mul,← mul_add]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hc) _

private theorem root_product (a b : ℝ≥0∞) : a^(1/2:ℝ) * b^(1/2:ℝ) ≤ a + b := by
  have h : (0:ℝ) ≤ 1/2 := by norm_num
  calc
    _ ≤ (a+b)^(1/2:ℝ) * (a+b)^(1/2:ℝ) := mul_le_mul'
      (ENNReal.rpow_le_rpow le_self_add h) (ENNReal.rpow_le_rpow le_add_self h)
    _ = a + b := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ h h]
      norm_num

theorem first_four (hf : Smooth s F) :
    H.mixed F 4 + H.bulk F 4 ≤ ENNReal.ofReal (firstCost K) * H.E F := by
  have hK := (H.P 0).one_le
  have hp := WeightedSlab.mixedCost_pos hK
  by_cases he : H.E F = ⊤
  · rw [he,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (firstCost_pos hK)).ne']
    exact le_top
  have hfin : H.E F < ⊤ := lt_top_iff_ne_top.mpr he
  have hE : H.E F = H.bulk F 2 + H.bulk (H.gradient F) 2 + H.bulk (H.DL F) 2 +
      H.cap F 2 + H.cap F 4 := rfl
  have b := H.weighted.bounds (H.pairing hf)
  have h4 := b.four
  have hb := b.bulk 4 (by simp)
  rw [H.length_list,H.spatial_list,H.temporal_list,H.xt_mixed hf] at h4
  rw [H.length_list,H.xt_mixed hf] at hb
  have hle : H.cap F 4 + (H.bulk (H.gradient F) 2 + H.bulk (H.DL F) 2) ≤ H.E F := by
    rw [hE,add_comm (H.cap F 4)]
    refine add_le_add ?_ le_rfl
    rw [add_assoc (H.bulk F 2)]
    exact le_add_self.trans le_self_add
  have hm : H.mixed F 4 ≤ ENNReal.ofReal (WeightedSlab.mixedCost K) * H.E F := by
    refine (h4 (lt_of_le_of_lt ?_ hfin) (lt_of_le_of_lt ?_ hfin) (lt_of_le_of_lt ?_ hfin)
      (lt_of_le_of_lt ?_ hfin)).trans (mul_le_mul_right ?_ _)
    · exact le_self_add.trans hle
    · rw [hE]
      simp only [add_assoc]
      exact le_self_add
    · exact (le_self_add.trans le_add_self).trans hle
    · exact (le_add_self.trans le_add_self).trans hle
    · exact (add_le_add le_rfl (root_product _ _)).trans hle
  refine (add_le_add hm (hb.trans (mul_le_mul_right hm _))).trans_eq ?_
  rw [firstCost,ENNReal.ofReal_mul hp.le,ENNReal.ofReal_add zero_le_one hp.le,ENNReal.ofReal_one]
  ring

/-- The constant is chosen before the plane, its duration, the rank and the field. -/
theorem first_energy_bounds (hK : 1 ≤ K) : ∃ C : ℝ, 0 < C ∧
    ∀ {s : ℝ} (H : PlaneEnergy K s) {r : ℕ} {F : SlabField 0 r}, Smooth s F →
      H.mixed F 2 ≤ ENNReal.ofReal C * (H.cap F 2 + H.bulk (H.DL F) 2) ∧
      H.mixed F 4 + H.bulk F 4 ≤ ENNReal.ofReal C * H.E F :=
  ⟨firstCost K,firstCost_pos hK,fun H _ _ hf => ⟨H.first_two hf,H.first_four hf⟩⟩

end Curvature.Optical.PlaneEnergy
