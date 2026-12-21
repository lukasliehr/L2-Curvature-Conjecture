import Curvature.Graph.Ambient.Cutoff
import Curvature.Regional.BulkMeasures.Coordinates

/-!
# A Borel spacetime square sum

Restrict the density before proving measurability, so that values
of the given array off the open slab remain arbitrary. Then split
the four-dimensional volume using the actual spacetime coordinates.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap
noncomputable section

namespace Curvature.Graph.Ambient
open Weighted (X)
open Sobolev (Domain axis directional MultiIndex coordinateDirections Hs)
open Einstein (point spacetime)
open Einstein.Iteration (openSlab isOpen_openSlab point_mem_openSlab)
open Weighted (weight weight_pos weight_ge_one)

local notation "F" => Einstein.X

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Q : F → V} {Y : ℝ × X → X} {D : Set X} {a T β S : ℝ} {j n : ℕ} {N : ℕ → ℝ}

theorem square_integral {A B : Type*} [MeasurableSpace A] [NormedAddCommGroup B]
    (f : A → B) (μ : Measure A) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero

def slab (a : ℝ) : Set F := (fun z => (spacetime.symm z).1) ⁻¹' timeSet a

theorem slab_measurable (a : ℝ) : MeasurableSet (slab a) :=
  measurableSet_Icc.preimage spacetime.symm.continuous.fst.measurable

theorem slab_subset (ha : 0 < a) : slab a ⊆ openSlab a := by
  intro z hz
  have ht : z 0 ∈ Icc (-(a/2)) (a/2) := hz
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

def raw (n : ℕ) (Q : F → V) (z : F) :=
  ‖weight (spacetime.symm z).2 • jet 2 Q z‖ ^ 2 +
    ∑ k ∈ Finset.range (n+1), ‖jet (2+k) Q z‖ ^ 2

def energy (a : ℝ) (n : ℕ) (Q : F → V) :=
  (slab a).indicator (fun z => ENNReal.ofReal (raw n Q z))

theorem raw_nonneg (n : ℕ) (Q : F → V) (z : F) : 0 ≤ raw n Q z :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem raw_continuous (n : ℕ) (hQ : ContDiffOn ℝ ∞ Q (openSlab a)) :
    ContinuousOn (raw n Q) (openSlab a) := by
  have hw := (Weighted.weight_smooth.continuous.comp spacetime.symm.continuous.snd).continuousOn
    (s := openSlab a)
  exact ((hw.smul (jet_continuous hQ 2)).norm.pow 2).add
    (continuousOn_finsetSum _ fun i _ => (jet_continuous hQ _).norm.pow 2)

theorem energy_measurable (n : ℕ) (ha : 0 < a) (hQ : ContDiffOn ℝ ∞ Q (openSlab a)) :
    Measurable (energy a n Q) := by
  apply measurable_of_restrict_of_restrict_compl (slab_measurable a)
  · have he : (slab a).restrict (energy a n Q) =
        fun z => ENNReal.ofReal (raw n Q z.val) :=
      funext fun z => indicator_of_mem z.property (fun z => ENNReal.ofReal (raw n Q z))
    rw [he]
    exact ((raw_continuous n hQ).mono (slab_subset ha)).restrict.measurable.ennreal_ofReal
  · have he : (slab a)ᶜ.restrict (energy a n Q) = fun _ => 0 :=
      funext fun z => indicator_of_notMem z.property (fun z => ENNReal.ofReal (raw n Q z))
    rw [he]
    exact measurable_const

theorem raw_point (n : ℕ) (Q : F → V) (t : ℝ) (x : X) :
    ENNReal.ofReal (raw n Q (point t x)) = ‖weight x • jet 2 Q (point t x)‖ₑ ^ 2 +
      ∑ k ∈ Finset.range (n+1), ‖jet (2+k) Q (point t x)‖ₑ ^ 2 := by
  rw [raw,ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [Einstein.spacetime_symm,Einstein.spacePart_point,
    ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]

def sliceCost (n : ℕ) (S : ℝ) (N : ℕ → ℝ) :=
  ENNReal.ofReal S ^ 2 + ∑ k ∈ Finset.range (n+1), ENNReal.ofReal (N (2+k)) ^ 2

theorem sliceCost_finite (n : ℕ) (S : ℝ) (N : ℕ → ℝ) : sliceCost n S N < ⊤ := by
  exact ENNReal.add_lt_top.mpr ⟨(ENNReal.pow_ne_top ENNReal.ofReal_ne_top).lt_top,
    ENNReal.sum_lt_top.mpr fun _ _ => (ENNReal.pow_ne_top ENNReal.ofReal_ne_top).lt_top⟩

theorem slice (ha : 0 < a) (hQ : ContDiffOn ℝ ∞ Q (openSlab a))
    (h₂ : ∀ t ∈ timeSet a, eLpNorm
      (fun x => weight x • jet 2 Q (point t x)) 2 volume ≤ ENNReal.ofReal S)
    (hh : ∀ i, 2 ≤ i → i ≤ 2+n → ∀ t ∈ timeSet a,
      eLpNorm (fun x => jet i Q (point t x)) 2 volume ≤ ENNReal.ofReal (N i))
    {t : ℝ} (ht : t ∈ timeSet a) :
    (∫⁻ x, energy a n Q (point t x)) ≤ sliceCost n S N := by
  have hc (i) : Continuous (fun x => jet i Q (point t x)) :=
    (jet_continuous hQ i).comp_continuous
      (spacetime.continuous.comp (continuous_const.prodMk continuous_id))
      (fun _ => slab_subset ha ht)
  have he (x : X) : energy a n Q (point t x) =
      ENNReal.ofReal (raw n Q (point t x)) := by
    rw [energy,indicator_of_mem (show point t x ∈ slab a from ht)]
  simp_rw [he,raw_point]
  have hw : Measurable (fun x => ‖weight x • jet 2 Q (point t x)‖ₑ ^ 2) :=
    ((Weighted.weight_smooth.continuous.smul (hc 2)).enorm).measurable.pow_const (2:ℕ)
  rw [lintegral_add_left hw,lintegral_finsetSum _
    (fun k _ => (hc (2+k)).enorm.measurable.pow_const (2:ℕ)),sliceCost]
  refine add_le_add ?_ (Finset.sum_le_sum fun k hk => ?_)
  · rw [← square_integral (fun x => weight x • jet 2 Q (point t x))]
    exact pow_le_pow_left₀ zero_le (h₂ t ht) 2
  · rw [← square_integral (fun x => jet (2+k) Q (point t x))]
    exact pow_le_pow_left₀ zero_le (hh (2+k) (by omega)
      (by have := Finset.mem_range.mp hk; omega) t ht) 2

def totalCost (a : ℝ) (n : ℕ) (S : ℝ) (N : ℕ → ℝ) :=
  sliceCost n S N * ENNReal.ofReal a

theorem totalCost_finite (a : ℝ) (n : ℕ) (S : ℝ) (N : ℕ → ℝ) : totalCost a n S N < ⊤ :=
  ENNReal.mul_lt_top (sliceCost_finite _ _ _) ENNReal.ofReal_lt_top

theorem total (ha : 0 < a) (hQ : ContDiffOn ℝ ∞ Q (openSlab a))
    (h₂ : ∀ t ∈ timeSet a, eLpNorm
      (fun x => weight x • jet 2 Q (point t x)) 2 volume ≤ ENNReal.ofReal S)
    (hh : ∀ i, 2 ≤ i → i ≤ 2+n → ∀ t ∈ timeSet a,
      eLpNorm (fun x => jet i Q (point t x)) 2 volume ≤ ENNReal.ofReal (N i)) :
    (∫⁻ z, energy a n Q z) ≤ totalCost a n S N := by
  have hm := energy_measurable n ha hQ
  rw [← Regional.Balance.Chart.volume_spacetime.lintegral_comp hm,Measure.volume_eq_prod,
    lintegral_prod (fun z : ℝ × X => energy a n Q (spacetime z))
      (hm.comp spacetime.continuous.measurable).aemeasurable]
  have hu : ∀ t : ℝ, (∫⁻ x : X, energy a n Q (spacetime (t,x))) ≤
      (timeSet a).indicator (fun _ => sliceCost n S N) t := by
    intro t
    by_cases ht : t ∈ timeSet a
    · rw [indicator_of_mem ht]
      exact slice ha hQ h₂ hh ht
    · have he (x : X) : energy a n Q (spacetime (t,x)) = 0 := by
        rw [energy,indicator_of_notMem (show spacetime (t,x) ∉ slab a from ht)]
      simp only [he,lintegral_zero,zero_le]
  refine (lintegral_mono hu).trans_eq ?_
  rw [lintegral_indicator (show MeasurableSet (timeSet a) from measurableSet_Icc),
    setLIntegral_const,timeSet,Real.volume_Icc,show a/2 - -(a/2) = a by ring]
  rfl

end Curvature.Graph.Ambient
