import Curvature.Aggregation.PrefixData.Basic
import Curvature.Aggregation.PrefixData.Fields
import Curvature.Green.Acceleration.Bounds
import Curvature.Strategy.Selected.PrefixNorms

/-!
# The second form and the lapse gradient on a prefix

For `st:fd147-3:magnitudes`. The lengths `|k|` and `|∇f|` of a framed product are the ones of the
Riemannian metrics of its leaves. On the selected prefix the elliptic estimate of a maximal leaf
bounds `k` in `L⁶(dμ_t)`, hence in `L⁶(dV)` since `n ≤ 1` and `S ≤ 1`, and the normalized lapse
bounds `sup|∇n|` and `sup|∇log n|`, all by the size `m ≤ η` of the prefix.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Aggregation.PrefixData

open Angular (Space)
open Bel (ChartPoint)
open Dispersive.Rays (TransportedDatum)
open Harmonic (volumeMeasure)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Lapse (Framed budgetFactor one_le_budgetFactor slab)
open Optical.NormalData (Event)

universe u

/-! ### Lengths on a framed product -/

section Product
variable {S : ℝ} (B : Framed S) {t : ℝ}

/-- The square sum of `|k|` in an orthonormal frame of the slice. -/
theorem secondLength_sq {J : Time.Domain} {D : NormalSlab J Space Space} {q : Event}
    (hq : q.1 ∈ J.carrier) {c : Basis (Fin 3) ℝ Space}
    (hc : Observer.OrthoFrame (D.slice q).toBilinForm c) :
    secondLength D q ^ 2 = ∑ i : Fin 3 × Fin 3, D.k q (c i.1) (c i.2) ^ 2 := by
  obtain ⟨b,h₀,hs,hb⟩ := PhaseSlab.adapted_frame D hq hc
  rw [secondLength,PhaseSlab.size_sq D hq hb]
  refine ((finTwoArrowEquiv (Fin 4)).sum_comp
    fun x => ‖Buffer.secondForm D q (b x.1) (b x.2)‖ ^ 2).trans ?_
  have hk (X Y : Event) : Buffer.secondForm D q X Y = D.k q X.2 Y.2 := rfl
  have hT : (D.T q).2 = 0 := rfl
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fin.sum_univ_succ]
  have e₁ : ∑ j, ‖Buffer.secondForm D q (b 0) (b j)‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun j _ => by
      rw [hk,h₀,hT,map_zero]
      simp
  rw [e₁,zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ,hk,h₀,hT,map_zero,norm_zero]
  simp only [hk,hs,Real.norm_eq_abs,sq_abs]
  ring

/-- `|k|` is the length of the second form of the leaf. -/
theorem secondLength_leaf (ht : t ∈ Icc 0 S) (x : Space) : secondLength B.product (t,x) =
    Green.LogLapse.K (B.leaf_riemannian ht) (B.leafK t) x := by
  have h₀ : 0 ≤ secondLength B.product (t,x) := PhaseSlab.size_nonneg _ _
  rw [B.K_eq ht x,← Real.sqrt_sq h₀,secondLength_sq (D := B.product) (q := (t,x)) ht
    (B.leafFrame_ortho ⟨ht,mem_univ x⟩)]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_)
  exact B.second_entry ht x i.1 i.2

theorem secondLength_continuousOn : ContinuousOn (secondLength B.product) (slab S) := by
  refine ContinuousOn.congr (f := fun z : ChartPoint =>
    √(∑ p : Fin 3 × Fin 3, B.kk p.1 p.2 z ^ 2)) ?_ fun z hz => ?_
  · exact (continuousOn_finsetSum _ fun p _ =>
      ((B.kk_smooth p.1 p.2).continuousOn.pow 2)).sqrt
  · exact (secondLength_leaf B hz.1 z.2).trans (B.K_eq hz.1 z.2)

/-- `|∇f|` is the length of the differential on the leaf. -/
theorem gradientLength_leaf (f : Event → ℝ) (ht : t ∈ Icc 0 S) (x : Space) :
    gradientLength B.product f (t,x) =
      (B.leaf_riemannian ht).differentialNorm (fun y => f (t,y)) x :=
  Green.Acceleration.length_eq (B.leaf_riemannian ht) (fun y => f (t,y)) x

/-- `|∇log n| ≤ 2|∇n|` for `n ≥ 1/2`. -/
theorem gradientLength_log (ht : t ∈ Icc 0 S) (x : Space) (hn : 1/2 ≤ B.n (t,x)) :
    gradientLength B.product (fun p => Real.log (B.n p)) (t,x) ≤
      2 * gradientLength B.product B.n (t,x) := by
  have hz : (t,x) ∈ slab S := ⟨ht,mem_univ _⟩
  have h₁ : Optical.Lapse.Framed.len (B.ds B.n) (t,x) =
      B.n (t,x) * Optical.Lapse.Framed.len B.aa (t,x) := by
    rw [Optical.Lapse.Framed.len,show (fun i => B.ds B.n i (t,x)) =
      fun i => B.n (t,x) * B.aa i (t,x) from funext fun i => B.ds_lapse hz i,
      Optical.Lapse.arrayNorm_smul,abs_of_pos (B.n_pos hz)]
    rfl
  rw [gradientLength_leaf B _ ht,gradientLength_leaf B _ ht,B.log_len ht x,
    B.differential_len B.lapse_smooth ht x,h₁]
  nlinarith [Optical.Lapse.Framed.len_nonneg B.aa (t,x)]

/-- A bound of the slice norms in `L⁶(dμ_t)` is one in `L⁶(dV)` for `n ≤ 1` and `S ≤ 1`. -/
theorem slabVolume_six {f : Event → ℝ} (hf : ContinuousOn f (slab S)) (hS : S ≤ 1)
    (hn : ∀ z ∈ slab S, B.n z ≤ 1) {a : ℝ≥0∞}
    (h : ∀ t ∈ Icc 0 S, eLpNorm (fun x => f (t,x)) 6 (B.leaf t) ≤ a) :
    eLpNorm f 6 (PhaseSlab.slabVolume B.product) ≤ a := by
  classical
  have hs : MeasurableSet (slab S) := measurableSet_Icc.prod .univ
  let g := (slab S).indicator f
  have hg : Measurable g := by
    rw [show g = (slab S).piecewise f 0 from (piecewise_eq_indicator (s := slab S) (f := f)).symm]
    exact hf.measurable_piecewise continuousOn_const hs
  have he : f =ᵐ[PhaseSlab.slabVolume B.product] g := by
    have hc : ∀ᵐ p ∂PhaseSlab.slabVolume B.product, p ∈ slab S :=
      (withDensity_absolutelyContinuous _ _).ae_le
        (ae_iff.mpr (PhaseSlab.flatVolume_compl B.product))
    filter_upwards [hc] with p hp
    exact (indicator_of_mem hp f).symm
  have hp {α : Type} [MeasurableSpace α] (u : α → ℝ) (μ : Measure α) :
      eLpNorm u 6 μ ^ 6 = ∫⁻ y, ‖u y‖ₑ ^ 6 ∂μ := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (f := u) (μ := μ) (p := 6) (by norm_num)
    simpa only [NNReal.coe_ofNat,ENNReal.rpow_ofNat,ENNReal.coe_ofNat] using h
  refine (ENNReal.pow_right_strictMono (n := 6) (by norm_num)).le_iff_le.mp ?_
  rw [eLpNorm_congr_ae he,hp,PhaseSlab.lintegral_slabVolume _ (hg.enorm.pow_const 6)]
  calc ∫⁻ t in Icc 0 S, ∫⁻ x, ENNReal.ofReal (B.product.n (t,x)) * ‖g (t,x)‖ₑ ^ 6
        ∂PhaseSlab.sliceVolume B.product t
      ≤ ∫⁻ _ in Icc 0 S, a ^ 6 := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        rw [Strategy.Provisional.sliceVolume_leaf B ht]
        refine le_trans (lintegral_mono fun x => ?_)
          ((hp (fun x => f (t,x)) (B.leaf t)).symm.trans_le (pow_le_pow_left' (h t ht) 6))
        have hz : (t,x) ∈ slab S := ⟨ht,mem_univ _⟩
        rw [show g (t,x) = f (t,x) from indicator_of_mem hz f]
        exact (mul_le_mul_left (ENNReal.ofReal_le_one.mpr (hn _ hz)) _).trans_eq (one_mul _)
    _ = a ^ 6 * ENNReal.ofReal S := by
        rw [setLIntegral_const,Real.volume_Icc,sub_zero]
    _ ≤ a ^ 6 := (mul_le_mul_right (ENNReal.ofReal_le_one.mpr hS) _).trans_eq (mul_one _)

end Product

/-! ### The selected prefix -/

namespace Base

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {C : BaseChoices p} {μ : Multipliers C.low} {ε : ℝ} (X : Base.{u} C μ ε)

/-- `‖k‖_{L⁶(dV)} ≤ Cm` and `sup|∇log n| ≤ Cm` with the constants of the maximal leaves and of the
normalized lapse. -/
theorem slice_bounds :
    eLpNorm (secondLength X.T.slab) 6 (PhaseSlab.slabVolume X.T.slab) ≤
      ENNReal.ofReal (budgetFactor * X.record.q.m) ∧
    ∀ q ∈ Icc 0 X.S ×ˢ (univ : Set Space),
      gradientLength X.T.slab (fun p => Real.log (X.T.slab.n p)) q ≤
        2 * (C.low.exterior.C * X.record.q.m) := by
  let B := X.record.datum.framed
  have hl := X.record.outputs.lapse
  have hs := X.record.sizes
  refine ⟨?_,fun q hq => ?_⟩
  · refine slabVolume_six B (secondLength_continuousOn B) X.record.length.2
      (fun z hz => (hl z hz).2) fun t ht => ?_
    have hb := X.record.datum.normalData.budget_le (hs.2.2.2.2.1.trans hs.2.2.2.2.2.1) ht
      (X.record.comparable ht)
    have h₆ := (Framed.budget_parts hb).second_six
    rw [B.leaf_volume ht]
    refine (le_of_eq ?_).trans h₆
    exact congrArg (fun f => eLpNorm f 6 _) (funext fun x => secondLength_leaf B ht x)
  · obtain ⟨t,x⟩ := q
    have h₁ := (Framed.critical_parts X.record.datum.normalData.toFramed
      (X.record.outputs.slice t hq.1)).gradient_sup
    have hm : 0 ≤ C.low.exterior.C * X.record.q.m :=
      mul_nonneg (zero_le_one.trans C.low.exterior.one_le_C)
        (X.record.scale.1.le.trans hs.2.2.2.1)
    have h₂ := (Framed.sliceSup_le_iff hq.1 _ hm).mp h₁ x
    refine (gradientLength_log B hq.1 x (hl (t,x) hq).1).trans ?_
    rw [gradientLength_leaf B _ hq.1]
    exact mul_le_mul_of_nonneg_left h₂ zero_le_two

end Base

end Curvature.Aggregation.PrefixData
