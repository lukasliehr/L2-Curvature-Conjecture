import Curvature.Optical.Bootstrap.GraphSource.QPath

/-!
# Spacetime control of the torsion source

Use the outgoing curvature flux for beta. Both factors in the
quadratic part have bounded fourth norm on every cut. Their
product therefore costs the square of the size, which is at most
the size itself, including when it vanishes.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphSource

open Sharp (X Cutoff time slab)
open Sharp.Frame (ListSpace basis)
open Massive (W₁ Covector ScalarPair)
open Sobolev (L2Class Hs)
open Sobolev.VectorDistribution (complexInjection L1Loc Test)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s t : ℝ} (A : SmallFace C p K₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

open CutTrace (first second)
open Tensor (oneFormEquiv)
open Massive.Correction.Bilinear (read_list read_apply second_list)
open Massive.FaceTraces.Inputs (fourCost)

local notation "D" => Planar.strip s

theorem quadratic_continuous (i : Fin 2) : ContinuousOn (quadratic A i) D := by
  have hc := Massive.Commutator.list_smooth A.setting (CutTrace.chi_smooth A.setting)
  have hk := Massive.Commutator.list_smooth A.setting A.setting.kappaBar_smooth
  have he (j l : Fin 2) : ContinuousOn (second A.setting A.setting.χ j l) D := by
    refine ((contDiffOn_piLp 2).mp hc ![j,l]).continuousOn.congr fun z _ => ?_
    exact (second_list _ _ _ _ _).symm
  have hb (j : Fin 2) : ContinuousOn (first A.setting A.setting.kappaBar j) D := by
    refine ((contDiffOn_piLp 2).mp hk ![j]).continuousOn.congr fun z _ => ?_
    rw [← read_list,read_apply]
  exact continuousOn_finsetSum _ fun j _ =>
    ((he j j).mul (hb i)).sub ((he i j).mul (hb j))

theorem Q_continuous (i : Fin 2) : ContinuousOn (first A.setting A.setting.torsionQ i) D := by
  have hh : ContinuousOn (fun z => ∑ j, CutTrace.entry A.setting i j z *
      A.setting.torsionComponent j z) D :=
    continuousOn_finsetSum _ fun j _ => (CutTrace.entry_smooth A.setting i j).continuousOn.mul
      (A.setting.torsion_continuous j)
  refine hh.congr fun z hz => ?_
  have he := congrArg (oneFormEquiv X (A.setting.torsionQ z))
    (Sobolev.sum_coord_axis (A.setting.e z.1 z.2 i))
  have hb (j : Fin 2) : Sobolev.axis j = basis j := by simp [basis,Sobolev.axis]
  simp only [map_sum,map_smul,smul_eq_mul,hb,A.setting.torsion_component hz] at he
  exact he.symm

theorem beta_continuous (i : Fin 2) : ContinuousOn (first A.setting A.setting.β i) D := by
  have hn := A.setting.n_smooth.continuousOn
  have hp : ∀ z ∈ D, A.setting.n z ≠ 0 :=
    fun z hz => (A.setting.P.n_pos (A.setting.on_face hz)).ne'
  refine ((quadratic_continuous A i).sub ((Q_continuous A i).div hn hp)).congr ?_
  intro z hz
  rw [Pi.sub_apply,Pi.div_apply,torsion A hz,mul_div_cancel_left₀ _ (hp z hz)]
  ring

theorem beta_bulk (i : Fin 2) :
    eLpNorm (first A.setting A.setting.β i) 2 (slab s) ≤ ENNReal.ofReal (fluxCost K₀ * η) := by
  have hh : eLpNorm (A.setting.length A.setting.β) 2 (A.B.measure A.z) ≤
      ENNReal.ofReal (K₀*η) :=
    le_trans (le_trans (le_trans (le_trans le_add_self le_self_add) le_self_add) le_self_add)
      A.bounds.flux
  refine (eLpNorm_mono_ae ?_).trans (unweight A hh)
  filter_upwards [RaySup.mem_strip s] with z hz
  rw [← read_list,read_apply,A.setting.list_length _ hz,Real.norm_of_nonneg (norm_nonneg _)]
  exact PiLp.norm_apply_le _ _

def torsionCost (K₀ : ℝ) := fluxCost K₀ + 4*(fourCost (massiveCost K₀))^2

theorem Q_component (i : Fin 2) :
    eLpNorm (first A.setting A.setting.torsionQ i) 2 (slab s) ≤
      ENNReal.ofReal (torsionCost K₀ * η) := by
  have hh := CutTrace.slab_two A.input.time.2 (quadratic_continuous A i)
    (fun t ht => (quadratic_bound A ⟨t,ht⟩ i).bound)
  have hk := zero_lt_one.trans_le A.input.one
  have hη := A.positive
  have he : 4 * (fourCost (massiveCost K₀) * η)^2 ≤ 4 * (fourCost (massiveCost K₀))^2 * η := by
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hη.le A.input.size.2 (by decide)) (by positivity)
  have hb := CutTrace.slab_measurable (beta_continuous A i)
  have hq := CutTrace.slab_measurable (quadratic_continuous A i)
  have hc : 0 ≤ fluxCost K₀ := by unfold fluxCost; positivity
  rw [torsionCost,add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  have hn := eLpNorm_add_le hb.neg hq (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [eLpNorm_neg] at hn
  refine le_trans (eLpNorm_mono_ae ?_) (hn.trans (add_le_add (beta_bulk A i)
    (hh.trans (ENNReal.ofReal_le_ofReal he))))
  filter_upwards [RaySup.mem_strip s] with z hz
  have h := A.B.lapse _ (A.setting.mem hz).1
  have h₁ : 0 ≤ A.setting.n z := (by norm_num : (0:ℝ) ≤ 1/2).trans h.1
  rw [torsion A hz,norm_mul,Real.norm_of_nonneg h₁]
  exact mul_le_of_le_one_left (norm_nonneg _) h.2

theorem Q_bulk :
    eLpNorm (A.setting.list A.setting.torsionQ) 2 (slab s) ≤
      ENNReal.ofReal (2*torsionCost K₀ * η) := by
  let v : PlaneEvent → X := fun z => WithLp.toLp 2 fun i => first A.setting A.setting.torsionQ i z
  have he (z) : v z = Massive.Correction.Bilinear.read (A.setting.list A.setting.torsionQ z) :=
    PiLp.ext fun i => (read_list _ _ _ i).symm
  have hn : eLpNorm (A.setting.list A.setting.torsionQ) 2 (slab s) = eLpNorm v 2 (slab s) :=
    eLpNorm_congr_norm_ae (.of_forall fun z => by rw [he,Massive.Correction.Bilinear.norm_read])
  let a (i : Fin 2) (z : PlaneEvent) := ‖v z i‖
  have ha : eLpNorm v 2 (slab s) ≤ ∑ j, eLpNorm (fun z => v z j) 2 (slab s) := by
    refine le_trans (b := eLpNorm (∑ j, a j) 2 (slab s)) (eLpNorm_mono fun z => ?_) ?_
    · rw [Finset.sum_apply,Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      exact Extension.Ball.Density.norm_gradient_le_sum _
    exact (eLpNorm_sum_le (f := a) (fun i _ =>
      (CutTrace.slab_measurable (Q_continuous A i)).norm) (by norm_num)).trans_eq
        (Finset.sum_congr rfl fun _ _ => eLpNorm_norm _)
  rw [Fin.sum_univ_two] at ha
  have hk := zero_lt_one.trans_le A.input.one
  have hη := A.positive
  have hh : 0 ≤ torsionCost K₀ := by unfold torsionCost fluxCost; positivity
  rw [hn,mul_assoc,two_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ha.trans (add_le_add (Q_component A 0) (Q_component A 1))

end Curvature.Optical.Bootstrap.GraphSource
