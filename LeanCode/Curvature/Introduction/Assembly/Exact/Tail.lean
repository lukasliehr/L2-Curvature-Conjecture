import Curvature.Introduction.Assembly.Exact.Jets
import Curvature.Introduction.Assembly.Exact.Weighted
import Curvature.Introduction.Development.EndCurvature.Transfer

/-!
# Finite intrinsic sizes from the decay test

For `st:ff001-1:exact`, every component of a Ricci jet or of a
differentiated second form is a finite sum of products. The total
derivative count is fixed and each product has at least one decaying
factor. The compact core contributes continuous bounded lengths.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature
open Harmonic (X metricMatrix volumeMeasure)
open Weighted (exterior Index degree vol weight weight_pos)
open Extension.Classical (classicalPartial)
open Calculus.ProductDerivative (Component Expression)
open Calculus.IntrinsicPolynomials (Expansion MultiTerm ricciJet secondJet)
open Initial (basis)

local notation "I" => 𝓘(ℝ,X)

private theorem product_decay {ι : Type*} {r δ B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (e : ι → ℕ) (f : ι → ℝ) (l : List ι) (h : ∀ a ∈ l, |f a| ≤ B * r ^ (-δ - (e a : ℝ))) :
    |(l.map f).prod| ≤ B ^ l.length * r ^ (-(l.length * δ) - ((l.map e).sum : ℝ)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hh := mul_le_mul (h a (by simp)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
      (abs_nonneg _) (mul_nonneg hB (Real.rpow_nonneg hr.le _))
    rw [List.map_cons,List.prod_cons,abs_mul]
    refine hh.trans_eq ?_
    rw [mul_mul_mul_comm,← Real.rpow_add hr,List.length_cons,List.map_cons,List.sum_cons,
      pow_succ' B,Nat.cast_succ,Nat.cast_add]
    congr 2
    ring

namespace DecayTest

universe u
variable {D : MaximalData.{u}} {m : ℕ} (T : DecayTest D m)

/-- One scalar factor of total derivative degree `|α|+1`. -/
theorem factor_decay (c : Component) {α : Index} (hα : degree α + 1 ≤ m + 2) {y : X}
    (hy : y ∈ exterior T.R) :
    |classicalPartial α (c.value T.G T.Q) y| ≤
      T.B * ‖y‖ ^ (-T.δ - ((degree α + 1 : ℕ) : ℝ)) := by
  have ho := (exterior T.R).isOpen
  cases c with
  | metric i a b =>
    have hG : ContDiffOn ℝ ∞ (fun z => T.G z - 1) (exterior T.R) :=
      T.data.metric.sub contDiffOn_const
    have hp : RicciCoordinates.part i T.G = ClassicalLapse.NFAtlas.part i (fun z => T.G z - 1) :=
      funext fun z => (congrArg (· (RicciCoordinates.axis i))
        (fderiv_sub_const (𝕜 := ℝ) (f := T.G) (x := z) 1)).symm
    have h := ClassicalLapse.NFAtlas.partial_post ho
      (ClassicalLapse.NFAtlas.part_regular ho hG i) (RicciCoordinates.coord a b) α hy
    dsimp only at h
    rw [ClassicalLapse.NFAtlas.inner_part ho hG α i hy] at h
    change |classicalPartial α (fun z => RicciCoordinates.part i T.G z a b) y| ≤ _
    rw [hp]
    refine (congrArg abs h).trans_le ((RicciCoordinates.entry_le _ a b).trans ?_)
    have hd := Weighted.degree_step α i
    exact (T.metric _ (hd.trans_le hα) y hy).trans_eq (by rw [hd])
  | second a b =>
    have h := ClassicalLapse.NFAtlas.partial_post ho T.data.second
      (RicciCoordinates.coord a b) α hy
    refine (congrArg abs h).trans_le ((RicciCoordinates.entry_le _ a b).trans
      ((T.second α (by omega) y hy).trans_eq ?_))
    push_cast
    congr 2
    ring

theorem inverse_box {y : X} (hy : y ∈ exterior T.L) :
    Harmonic.ExteriorChart.Orders.Box T.G y (√3 * 2) :=
  Development.EndCurvature.inverse_box (χ := T.tailChart) D.metric T.tailChart_atlas
    T.tailChart_comparison (T.tailChart_target.ge hy)

/-- A homogeneous expression of degree `d` decays with one factor of
the metric rate and all `d` derivatives. -/
theorem expansion_decay {d : ℕ} (hd : d ≤ m+2) {v : Expression} (hv : Expansion d v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ exterior T.L, |v T.G T.Q y| ≤ C * ‖y‖ ^ (-(T.δ + d)) := by
  obtain ⟨l,hl,he⟩ := hv
  suffices H : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ exterior T.L,
      |(l.map fun t => t.value T.G T.Q y).sum| ≤ C * ‖y‖ ^ (-(T.δ + d)) by
    obtain ⟨C,hC,h⟩ := H
    exact ⟨C,hC,fun y hy => by rw [he T.data y (T.tail_subset hy)]; exact h y hy⟩
  clear he
  induction l with
  | nil => exact ⟨0,le_rfl,fun _ _ => by simp⟩
  | cons t l ih =>
    obtain ⟨C,hC,hc⟩ := ih fun a ha => hl a (List.mem_cons_of_mem _ ha)
    obtain ⟨b,hb,hb'⟩ := Harmonic.ExteriorChart.Orders.coefficient_bound t.coeff
      (by positivity : 0 ≤ √3 * 2)
    obtain ⟨h₁,-,h₂⟩ := hl t (by simp)
    have hB := T.positive.le
    refine ⟨b * T.B ^ t.factors.length + C,by positivity,fun y hy => ?_⟩
    have hy₁ : 1 ≤ ‖y‖ := T.one_lt.le.trans (le_of_lt hy)
    rw [List.map_cons,List.sum_cons,add_mul]
    refine (abs_add_le ..).trans (add_le_add ?_ (hc y hy))
    rw [MultiTerm.value,abs_mul,mul_assoc]
    refine mul_le_mul (hb' _ fun i => T.inverse_box hy i.1 i.2) ?_ (abs_nonneg _) hb
    have hp := product_decay (zero_lt_one.trans_le hy₁) hB (δ := T.δ)
      (fun a : Component × Index => degree a.2 + 1)
      (fun a => classicalPartial a.2 (a.1.value T.G T.Q) y) t.factors fun a ha =>
        T.factor_decay a.1 ((List.single_le_sum (by simp) _ (List.mem_map_of_mem ha)).trans
          (h₂.trans_le hd)) (T.tail_subset hy)
    rw [h₂] at hp
    refine hp.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hy₁ ?_) (pow_nonneg hB _))
    have hn : (1:ℝ) ≤ t.factors.length := by exact_mod_cast h₁
    linarith [le_mul_of_one_le_left T.rate_pos.le hn]

theorem rpow_finite {p r : ℝ} (hp : 3/2 < p) (hr : 1 ≤ r) :
    eLpNorm (fun y : X => ‖y‖ ^ (-p)) 2 (vol (exterior r)) < ⊤ := by
  have hw : MemLp (fun y : X => weight y ^ (-p)) 2 volume := by
    have hc : Continuous (fun y : X => weight y ^ (-p)) :=
      (Weighted.weight_smooth.rpow_const_of_ne fun x => (weight_pos x).ne').continuous
    refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
      ((weight_integrable (p := 2*p) (by linarith)).congr (.of_forall fun y => ?_))
    change weight y ^ (-(2*p)) = (weight y ^ (-p)) ^ 2
    rw [← Real.rpow_mul_natCast (weight_pos y).le]
    congr 1
    push_cast
    ring
  have hm : AEStronglyMeasurable (fun y : X => ‖y‖ ^ (-p)) (vol (exterior r)) :=
    (measurable_norm.pow_const _).aestronglyMeasurable
  refine ((hw.restrict _).of_le_mul (c := √2 ^ p) hm ?_).2
  filter_upwards [ae_restrict_mem (exterior r).isOpen.measurableSet] with y hy
  rw [Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.rpow_nonneg (weight_pos y).le _)]
  exact norm_rpow_le (hr.trans (le_of_lt hy)) (by linarith)

/-- Square integrability of one regular covariant tensor whose tail
components decay faster than the critical power. -/
theorem tensor_finite {q : ℕ} {F : Tensor.Field X D.M 0 q}
    (hF : Coarea.RegularTensor I basis ∞ F) {p : ℝ} (hp : 3/2 < p)
    (h : ∀ a, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ exterior T.L,
      |Tensor.inChart basis T.tailChart F Fin.elim0 a y| ≤ C * ‖y‖ ^ (-p)) :
    D.metric.tensorL2 F < ⊤ := by
  choose C hC hb using h
  have hs : 0 ≤ ∑ a, C a := Finset.sum_nonneg fun a _ => hC a
  have hl := Development.EndCurvature.lengthFactor_nonneg q
  have hc := D.metric.continuous_tensorNorm_regular hF
  have ha := rpow_finite hp T.one_lt.le
  have ht : MemLp (fun x => D.metric.tensorNorm (F x)) 2
      ((volumeMeasure D.metric).restrict T.tailChart.source) := by
    refine ⟨hc.aestronglyMeasurable,(Development.EndCurvature.transfer D.metric T.tailChart_atlas
      T.tailChart_target T.tailChart_comparison (a := fun y : X => ‖y‖ ^ (-p))
      (mul_nonneg hl hs) (fun y hy => ?_) (ENNReal.ofReal_toReal ha.ne).ge).trans_lt
        ENNReal.ofReal_lt_top⟩
    rw [Real.norm_of_nonneg (show 0 ≤ D.metric.tensorNorm _ from Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _),mul_assoc]
    exact Development.EndCurvature.length_bound D.metric T.tailChart_atlas
      T.tailChart_comparison hy F (mul_nonneg hs (Real.rpow_nonneg (norm_nonneg y) _))
      fun a => (hb a y (T.tailChart_target.le hy)).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun b _ => hC b) (Finset.mem_univ a))
        (Real.rpow_nonneg (norm_nonneg y) _))
  have hk := T.tailChart_compact
  rw [← hk.isClosed.closure_eq] at hk
  have hi : MemLp (fun x => D.metric.tensorNorm (F x)) 2
      ((volumeMeasure D.metric).restrict T.tailChart.sourceᶜ) :=
    D.metric.memLp_tensorNorm_of_compact _ 2 hk hc.continuousOn
  classical
  have hh := MemLp.piecewise T.tailChart.open_source.measurableSet ht hi
  rw [piecewise_same] at hh
  exact hh.2

include T in
/-- All intrinsic sizes through the order of the test are finite. -/
theorem size_finite : D.P m < ⊤ := by
  refine D.P_lt_top_iff.mpr fun j hj => ?_
  have hd : j + 2 ≤ m + 2 := Nat.add_le_add_right hj 2
  have hp : 3/2 < T.δ + (j + 2 : ℕ) := by
    push_cast
    linarith [T.rate,(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have hh := Calculus.IntrinsicPolynomials.intrinsic_polynomials j
  constructor
  · refine T.tensor_finite (D.metric.regular_ricciJetTensor
      (chartExtensions_of_smooth contMDiff_id) basis j) hp fun a => ?_
    obtain ⟨C,hC,hc⟩ := T.expansion_decay hd (hh a (fun _ => 0)).1
    refine ⟨C,hC,fun y hy => ?_⟩
    rw [Introduction.Assembly.Exact.ricci_components (k := D.k) D.metric T.tailChart_atlas j _ a
      (T.tailChart_target.ge hy)]
    exact hc y hy
  · refine T.tensor_finite (D.metric.covJets_regular D.k_regular.coarea (j+1)) hp fun a => ?_
    obtain ⟨C,hC,hc⟩ := T.expansion_decay hd (hh (fun _ => 0) a).2
    refine ⟨C,hC,fun y hy => ?_⟩
    rw [Introduction.Assembly.Exact.second_components D.metric T.tailChart_atlas D.k_regular j _ a
      (T.tailChart_target.ge hy)]
    exact hc y hy

end DecayTest
end Curvature
