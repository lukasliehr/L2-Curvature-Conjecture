import Curvature.Optical.Massive.Correction.Increment.Integral
import Curvature.Optical.Massive.Correction.Increment.Rates

/-!
# Increments in the spatial pivot for fixed jet data

The two values of the coefficient expression use the same spatial
representatives. The bound is uniform over all closed subintervals
and degenerates to zero when the two times agree.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Massive.Correction.Increment

open Sharp (X Cutoff)
open Heat.Parameter (Time)
open Sobolev (Gradient)
open CutTrace (Base Pair entry first second source)
open Commutator (connection K)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {C₀ h η s N : ℝ} (H : Face C₀ h η s E M) (hc : h + η ≤ (2*C₀)⁻¹) (χ : Cutoff)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (D : Block W)
    {a b : Time s} {w : X → W} {p : X → Gradient 2 W}

local notation "G" => H.toSetting

theorem rates_measurable (hw : AEStronglyMeasurable w volume)
    (hp : AEStronglyMeasurable p volume) (a b : Time s) :
    AEStronglyMeasurable (fun z : Base => rates G D (w z.2) (p z.2) z)
      ((volume.restrict (Icc (a:ℝ) b)).prod volume) := by
  let μ : Measure Base := (volume.restrict (Icc (a:ℝ) b)).prod volume
  have he {f : Base → ℝ} (hf : ContDiffOn ℝ ∞ f (ClosedData.cylinder 0 s X)) :
      AEStronglyMeasurable f μ := by
    dsimp only [μ]
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (hf.continuousOn.mono (prod_mono (Icc_subset_Icc a.property.1 b.property.2)
      Subset.rfl)).aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have hs : AEStronglyMeasurable (fun z : Base => D.S (w z.2)) μ :=
    D.S.continuous.comp_aestronglyMeasurable hw.comp_snd
  have hq (j : Pair) : AEStronglyMeasurable (fun z : Base => p z.2 j) μ :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => W) j).comp_aestronglyMeasurable hp.comp_snd
  have hu (k : Pair) : AEStronglyMeasurable
      (fun z : Base => covariant G D k (w z.2) (p z.2) z) μ := by
    have hh (j) := (he (CutTrace.entry_smooth G k j)).smul (hq j)
    simp only [covariant, Fin.sum_univ_two]
    exact ((hh 0).add (hh 1)).add ((he (Commutator.connection_smooth G k)).smul hs)
  have hr (i : Pair) : AEStronglyMeasurable
      (fun z : Base => rate G D i (w z.2) (p z.2) z) μ := by
    have hh (k) := (he (Commutator.K_smooth G i k)).smul (hu k)
    simp only [rate, Fin.sum_univ_two]
    exact ((hh 0).add (hh 1)).neg.add ((he (residual_smooth G i)).smul hs)
  let L : W × W → Gradient 2 W := fun x => WithLp.toLp 2 ![x.1,x.2]
  have hl : Continuous L := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i
    · exact continuous_fst
    exact continuous_snd)
  refine (hl.comp_aestronglyMeasurable ((hr 0).prodMk (hr 1))).congr ?_
  exact .of_forall fun z => PiLp.ext fun i => by fin_cases i <;> rfl

include hc χ in
theorem estimate [CompleteSpace W] (hw : Bound ⊤ w N) (hp : Bound 4 p N) (hab : a ≤ b) :
    eLpNorm (fun x => values G D (w x) (p x) (b,x) - values G D (w x) (p x) (a,x))
      2 volume ≤ ENNReal.ofReal (cost C₀ D * η * N * ((b:ℝ)-a)) := by
  have hN := hw.nonneg
  have hη := (H.slices a).size.1
  have hC := cost_nonneg D H.one
  refine interval (F := fun z => values G D (w z.2) (p z.2) z)
    («G» := fun z => rates G D (w z.2) (p z.2) z)
    a.property.1 hab b.property.2 (by positivity)
    (rates_measurable H D hw.ae hp.ae a b) ?_ ?_ ?_
  · exact fun x => RaySup.ray (rates_smooth G D (w x) (p x)).continuousOn x
  · exact fun x t ht => derivative G D (z := (t,x)) (ClosedData.mem ht) (w x) (p x)
  exact fun t ht => (rates_bound H hc χ D
    ⟨t,Icc_subset_Icc a.property.1 b.property.2 ht⟩ hw hp).bound

end Curvature.Optical.Massive.Correction.Increment
