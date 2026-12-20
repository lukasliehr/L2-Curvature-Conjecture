import Curvature.Harmonic.ComposeCutoff.Slots
import Curvature.Measure.Mollifier.Weak

/-!
# Mixed convergence for the finite chart construction

For `st:fd019-3:gluing`, use the Euclidean norms of the full ordered
arrays. The sum and coordinate bounds hold on any open domain, even
when empty. Only the order zero term of a constant uses finite volume.
-/

open Filter MeasureTheory Metric Set Finset
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Harmonic.Mixed

open LimitNotation Sobolev
open Sobolev.Morrey (supSize)
open Weighted (StringIndex directions)

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Set X}
    {f f' : ℕ → X → E} {u u' : X → E}

/-- Since O is open, equality there identifies all classical derivatives
at its points. Equality outside O is unnecessary. -/
theorem congr (h : Mixed O f u) (ho : IsOpen O)
    (hf : ∀ᶠ n in atTop, EqOn (f n) (f' n) O) (hu : EqOn u u' O) :
    Mixed O f' u' := by
  have he (j) : ∀ᶠ n in atTop, EqOn (classicalArray j (f n - u))
      (classicalArray j (f' n - u')) O := by
    filter_upwards [hf] with n hn x hx
    have hg := (hn.eventuallyEq_of_mem (ho.mem_nhds hx)).sub
      (hu.eventuallyEq_of_mem (ho.mem_nhds hx))
    exact PiLp.ext fun σ => (directional_congr hg (directions σ)).eq_of_nhds
  constructor
  · intro j hj
    refine (h.sup j hj).congr' ?_
    filter_upwards [he j] with n hn
    exact iSup_congr fun x => iSup_congr fun hx => congrArg (‖·‖ₑ) (hn hx)
  · intro j hj
    refine (h.two j hj).congr' ?_
    filter_upwards [he j] with n hn
    exact eLpNorm_congr_ae ((ae_restrict_mem ho.measurableSet).mono fun _ hx => hn hx)

private theorem measurable_array (ho : IsOpen O) (hu : ContDiffOn ℝ ∞ u O) (j : ℕ) :
    AEStronglyMeasurable (classicalArray j u) (volume.restrict O) := by
  have hc : ContinuousOn (classicalArray j u) O := by
    apply Continuous.comp_continuousOn (PiLp.continuous_toLp 2 _)
    apply continuousOn_pi.mpr
    intro σ
    exact (slot_continuous ho hu σ).congr (fun _ hx => classical_eq_slot ho hu σ hx)
  exact hc.aestronglyMeasurable ho.measurableSet

private theorem finite_bound [Fintype ι] {g : ι → ℕ → X → F} {v : ι → X → F}
    (ho : IsOpen O) (h : ∀ i, Mixed O (g i) (v i))
    (hg : ∀ᶠ n in atTop, ∀ i, ContDiffOn ℝ ∞ (g i n - v i) O)
    (hb : ∀ᶠ n in atTop, ∀ j, ∀ x ∈ O,
      ‖classicalArray j (f n - u) x‖ ≤ ∑ i, ‖classicalArray j (g i n - v i) x‖) :
    Mixed O f u := by
  constructor
  · intro j hj
    have ht := tendsto_finsetSum (a := fun _ => (0:ℝ≥0∞)) univ (fun i _ => (h i).sup j hj)
    rw [sum_const_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [hb] with n hn
    refine iSup₂_le fun x hx => ?_
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (hn j x hx)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
    exact sum_le_sum fun i _ => (ofReal_norm _).le.trans (le_iSup₂_of_le x hx le_rfl)
  · intro j hj
    have ht := tendsto_finsetSum (a := fun _ => (0:ℝ≥0∞)) univ (fun i _ => (h i).two j hj)
    rw [sum_const_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [hg,hb] with n hm hn
    let a (i : ι) (x : X) := ‖classicalArray j (g i n - v i) x‖
    refine (eLpNorm_mono_ae_real (g := ∑ i, a i) ?_).trans ?_
    · filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      rw [Finset.sum_apply]
      exact hn j x hx
    · exact (eLpNorm_sum_le (f := a) (fun i _ => (measurable_array ho (hm i) j).norm)
        (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans_eq (sum_congr rfl fun _ _ => eLpNorm_norm _)

private theorem array_sum [Fintype ι] {v : ι → X → E}
    (ho : IsOpen O) (hv : ∀ i, ContDiffOn ℝ ∞ (v i) O)
    (j : ℕ) {x : X} (hx : x ∈ O) :
    classicalArray j (fun y => ∑ i, v i y) x = ∑ i, classicalArray j (v i) x := by
  apply PiLp.ext
  intro σ
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : StringIndex j => E) σ
  change _ = L (∑ i, classicalArray j (v i) x)
  rw [map_sum,classical_eq_slot ho (ContDiffOn.sum fun i _ => hv i) σ hx,slot,
    iteratedFDeriv_fun_sum_apply (f := v) (fun i _ => ((hv i).contDiffAt
      (ho.mem_nhds hx)).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)),
    _root_.sum_apply]
  exact sum_congr rfl fun i _ => (classical_eq_slot ho (hv i) σ hx).symm

/-- Finite sums use the same domain and index of convergence. -/
theorem sum [Fintype ι] {g : ι → ℕ → X → E} {v : ι → X → E}
    (ho : IsOpen O) (hg : ∀ i, ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (g i n) O)
    (hv : ∀ i, ContDiffOn ℝ ∞ (v i) O) (h : ∀ i, Mixed O (g i) (v i)) :
    Mixed O (fun n x => ∑ i, g i n x) (fun x => ∑ i, v i x) := by
  have hd : ∀ᶠ n in atTop, ∀ i, ContDiffOn ℝ ∞ (g i n - v i) O := by
    filter_upwards [eventually_all.mpr hg] with n hn i
    exact (hn i).sub (hv i)
  apply finite_bound ho h hd
  filter_upwards [hd] with n hn j x hx
  rw [show (fun x => ∑ i, g i n x) - (fun x => ∑ i, v i x) =
    (fun x => ∑ i, (g i n - v i) x) by funext; simp only [Pi.sub_apply,sum_sub_distrib],
    array_sum ho hn j hx]
  exact norm_sum_le _ _

section Coordinates

variable [Fintype ι] {g : ℕ → X → EuclideanSpace ℝ ι} {v : X → EuclideanSpace ℝ ι}

/-- Projecting the target coordinate commutes with every derivative
slot. The two finite square sums may be taken in either order. -/
private theorem array_coord_bound (ho : IsOpen O) (hv : ContDiffOn ℝ ∞ v O)
    (j : ℕ) {x : X} (hx : x ∈ O) :
    ‖classicalArray j v x‖ ≤ ∑ i, ‖classicalArray j (fun y => v y i) x‖ := by
  let L (i : ι) := EuclideanSpace.proj (𝕜 := ℝ) i
  have he (σ : StringIndex j) (i : ι) :
      classicalArray j v x σ i = classicalArray j (fun y => v y i) x σ := by
    change _ = classicalArray j (L i ∘ v) x σ
    rw [classical_eq_slot ho hv σ hx,
      classical_eq_slot ho ((L i).contDiff.comp_contDiffOn hv) σ hx,slot,slot,
      (L i).iteratedFDeriv_comp_left (hv.contDiffAt (ho.mem_nhds hx))
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)]
    rfl
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℝ), he]
  rw [Finset.sum_comm]
  exact (sum_congr rfl fun i _ =>
    (PiLp.norm_sq_eq_of_L2 _ (classicalArray j (fun y => v y i) x)).symm).trans_le
    (sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _)

/-- The scalar test convergence in the approximation data suffices
for vector-valued tests. -/
theorem of_coordinates (ho : IsOpen O)
    (hg : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (g n) O) (hv : ContDiffOn ℝ ∞ v O)
    (h : ∀ i, Mixed O (fun n x => g n x i) (fun x => v x i)) : Mixed O g v := by
  refine finite_bound ho h ?_ ?_
  · filter_upwards [hg] with n hn i
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn (hn.sub hv)
  · filter_upwards [hg] with n hn j x hx
    exact array_coord_bound (v := g n - v) ho (hn.sub hv) j hx

end Coordinates

theorem add (h : Mixed O f u) (h' : Mixed O f' u') (ho : IsOpen O)
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) O) (hu : ContDiffOn ℝ ∞ u O)
    (hf' : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f' n) O) (hu' : ContDiffOn ℝ ∞ u' O) :
    Mixed O (fun n x => f n x + f' n x) (fun x => u x + u' x) := by
  let g : Bool → ℕ → X → E := fun b => cond b f f'
  let v : Bool → X → E := fun b => cond b u u'
  have hg (b) : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (g b n) O := by
    cases b
    · exact hf'
    · exact hf
  have hv (b) : ContDiffOn ℝ ∞ (v b) O := by
    cases b
    · exact hu'
    · exact hu
  have hm (b) : Mixed O (g b) (v b) := by
    cases b
    · exact h'
    · exact h
  simpa only [g,v,Fintype.sum_bool,cond_true,cond_false] using sum ho hg hv hm

private theorem slot_const_succ {m : ℕ} (σ : StringIndex (m+1)) (c : E) :
    slot σ (fun _ => c) = 0 := by
  funext x
  rw [slot,iteratedFDeriv_succ_const]
  rfl

theorem const {c : ℕ → E} {a : E} (ho : IsOpen O) (hO : volume O < ⊤)
    (hc : Tendsto c atTop (𝓝 a)) :
    Mixed O (fun n _ => c n) (fun _ => a) := by
  refine of_slots ho (.of_forall fun _ => contDiffOn_const) contDiffOn_const ?_ ?_
  · rintro (_ | m) _ σ
    · simpa only [slot_zero] using hc.tendstoUniformlyOn_const O
    · simp only [slot_const_succ]
      exact tendsto_const_nhds.tendstoUniformlyOn_const O
  · rintro (_ | m) _ σ
    · simp only [slot_zero,Pi.sub_def,eLpNorm_const' _ (by norm_num : (2:ℝ≥0∞) ≠ 0)
        (by simp),Measure.restrict_apply_univ]
      have ht := ENNReal.Tendsto.mul_const (hc.sub_const a).enorm
        (.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity : 0 ≤ 1 / (2:ℝ≥0∞).toReal) hO.ne))
      simpa only [sub_self,enorm_zero,zero_mul] using ht
    · simp [slot_const_succ]

/-- Recentring costs just the norm of the constant at order zero. -/
theorem sub_const {c : ℕ → E} (h : Mixed O f u) (ho : IsOpen O) (hO : volume O < ⊤)
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) O) (hu : ContDiffOn ℝ ∞ u O)
    (hc : Tendsto c atTop (𝓝 0)) :
    Mixed O (fun n x => f n x - c n) u := by
  have hh : Tendsto (fun n => -c n) atTop (𝓝 0) := by simpa using hc.neg
  simpa only [sub_eq_add_neg,add_zero] using
    h.add (const ho hO hh) ho hf hu (.of_forall fun _ => contDiffOn_const) contDiffOn_const

end Curvature.Harmonic.Mixed
