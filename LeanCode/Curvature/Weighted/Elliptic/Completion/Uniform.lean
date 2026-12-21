import Curvature.Weighted.Elliptic.Geometry
import Curvature.Green.Energy
import Curvature.Green.Comparison
import Curvature.Sequence.GlobalSobolev.Overlap

/-!
# Transferring a test Sobolev inequality between metrics

For Lemma 16.8, compare any two metrics on a fixed atlas. Partition
the manifold into the disjoint pieces of a finite chart cover before
adding the sixth and second powers. A single metric with a Sobolev
estimate can then serve as the reference for the entire atlas.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Weighted.Elliptic
open Green (covectorLength)
open Harmonic (volumeMeasure)
open Hilbert.ManifoldEnergy (SobolevBound tests)

section Measure
variable {M ι : Type*} [MeasurableSpace M] [Fintype ι]

theorem compare_on_cover (μ ν : Measure M) (u v : M → ℝ) (C : ℝ≥0∞)
    (U : ι → Set M) (hm : ∀ i, MeasurableSet (U i)) (hc : ⋃ i, U i = univ)
    {p : ℕ} (hp : 0 < p) (h : ∀ i E, E ⊆ U i → MeasurableSet E →
      eLpNorm u p (μ.restrict E) ≤ C * eLpNorm v p (ν.restrict E)) :
    eLpNorm u p μ ≤ C * eLpNorm v p ν := by
  let e := (Fintype.equivFin ι).symm
  let W := U ∘ e
  have hw : ⋃ i, W i = univ := (e.surjective.iUnion_comp U).trans hc
  have hb (i) : MeasurableSet (disjointed W i) := by
    rw [disjointed_eq_inter_compl]
    exact (hm (e i)).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => (hm (e j)).compl)
  have he (ξ : Measure M) (f : M → ℝ) :
      eLpNorm f p ξ ^ p = ∑' i, eLpNorm f p (ξ.restrict (disjointed W i)) ^ p := by
    have hh := Measure.restrict_iUnion (μ := ξ) (disjoint_disjointed W) hb
    rw [iUnion_disjointed,hw,Measure.restrict_univ] at hh
    simp_rw [fun ξ => Sequence.GlobalSobolev.power ξ f hp]
    exact (congrArg (fun ρ => ∫⁻ y, ‖f y‖ₑ ^ p ∂ρ) hh).trans (lintegral_sum_measure _ _)
  apply Sequence.GlobalSobolev.le_of_power hp
  rw [mul_pow,he μ u,he ν v,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ zero_le (h (e i) _ (disjointed_subset W i) (hb i)) _

end Measure

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    {g g' : BilinearField I M} {hg : IsRiemannian I g} {hg' : IsRiemannian I g'}
    (A : CoreAtlas M) {Λ Λ' : ℝ}
    (h : ∀ i, Green.Comparison g (A.chart i) (A.chart i).source Λ)
    (h' : ∀ i, Green.Comparison g' (A.chart i) (A.chart i).source Λ')
    (hΛ : 1 ≤ Λ) (hΛ' : 1 ≤ Λ')

include h h' hΛ hΛ' in
theorem CoreAtlas.scalar_six (f : M → ℝ) :
    eLpNorm f 6 (volumeMeasure hg) ≤ ENNReal.ofReal (Λ ^ (1/4:ℝ) * Λ' ^ (1/4:ℝ)) *
      eLpNorm f 6 (volumeMeasure hg') := by
  have hl := zero_lt_one.trans_le hΛ
  have hr := zero_lt_one.trans_le hΛ'
  rw [ENNReal.ofReal_mul (by positivity)]
  have he : 3 / (2 * (6:ℝ≥0∞).toReal) = 1/4 := by norm_num
  have hh := compare_on_cover (volumeMeasure hg) (volumeMeasure hg') f f
    (ENNReal.ofReal (Λ ^ (1/4:ℝ)) * ENNReal.ofReal (Λ' ^ (1/4:ℝ)))
    (fun i => (A.chart i).source) (fun i => (A.chart i).open_source.measurableSet)
    A.cover_all (by decide : 0 < 6) (fun i E hi hm => by
      have ha := ((h i).mono hi).scalar hg (A.atlas i) hm.nullMeasurableSet f 6
      have hb := ((h' i).mono hi).scalar hg' (A.atlas i) hm.nullMeasurableSet f 6
      dsimp only at ha hb
      rw [he] at ha hb
      rw [mul_assoc]
      exact ha.1.trans (mul_le_mul_right hb.2 _))
  simpa only [Nat.cast_ofNat] using hh

include h h' hΛ hΛ' in
theorem CoreAtlas.covector_two (q : ∀ x : M, TangentSpace I x →L[ℝ] ℝ) :
    eLpNorm (covectorLength g' q) 2 (volumeMeasure hg') ≤
      ENNReal.ofReal (Λ' ^ (5/4:ℝ) * Λ ^ (5/4:ℝ)) *
      eLpNorm (covectorLength g q) 2 (volumeMeasure hg) := by
  have hl := zero_lt_one.trans_le hΛ
  have hr := zero_lt_one.trans_le hΛ'
  rw [ENNReal.ofReal_mul (by positivity)]
  have hh := compare_on_cover (volumeMeasure hg') (volumeMeasure hg)
    (covectorLength g' q) (covectorLength g q)
    (ENNReal.ofReal (Λ' ^ (5/4:ℝ)) * ENNReal.ofReal (Λ ^ (5/4:ℝ)))
    (fun i => (A.chart i).source) (fun i => (A.chart i).open_source.measurableSet)
    A.cover_all (by decide : 0 < 2) (fun i E hi hm => by
      have ha := ((h' i).mono hi).covector_l2 hg' (A.atlas i) hm.nullMeasurableSet q
      have hb := ((h i).mono hi).covector_l2 hg (A.atlas i) hm.nullMeasurableSet q
      rw [mul_assoc]
      exact ha.1.trans (mul_le_mul_right hb.2 _))
  simpa only [Nat.cast_ofNat] using hh

include h h' hΛ hΛ' in
theorem CoreAtlas.transfer {S : ℝ} (hs : SobolevBound hg' S) :
    SobolevBound hg (Λ^(3/2:ℝ) * (Λ'^(3/2:ℝ) * S)) := by
  have hl := zero_lt_one.trans_le hΛ
  have hr := zero_lt_one.trans_le hΛ'
  have hn := hs.1
  refine Green.Energy.standing_iff.mpr ⟨by positivity,fun t => ?_⟩
  letI : IsLocallyFiniteMeasure (volumeMeasure hg') :=
    (hg'.toSmoothMetric.volumeMeasure_properties _).1
  have hv : MemLp t.val 6 (volumeMeasure hg') :=
    t.property.1.continuous.memLp_of_hasCompactSupport t.property.2
  have hd := Green.Energy.test_mem t hg
  have ha := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.2.ne)
    (A.scalar_six (hg := hg) (hg' := hg') h h' hΛ hΛ' t.val)
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd.2.ne)
    (A.covector_two (hg := hg) (hg' := hg') h h' hΛ hΛ' (mvfderiv I t.val))
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at ha hb
  have hx := (Green.Energy.standing_iff.mp hs).2 t
  refine ha.trans ((mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_left hb hn))
    (by positivity)).trans_eq ?_)
  rw [show (3:ℝ)/2 = 1/4 + 5/4 by norm_num,Real.rpow_add hl,Real.rpow_add hr]
  ring

/-- An atlas-only constant suffices even if there is no metric meeting
the comparison tests. One witness in the nonempty case fixes all
numerical factors before the new metric is given. -/
theorem CoreAtlas.common (hS : ∀ {g : BilinearField I M} (hg : IsRiemannian I g)
    (D : AtlasData hg), D.toCoreAtlas = A → ∃ S : ℝ, 0 < S ∧ SobolevBound hg S) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : BilinearField I M} (hg : IsRiemannian I g)
      (D : AtlasData hg), D.toCoreAtlas = A → SobolevBound hg (D.Λ^(3/2:ℝ) * C) := by
  by_cases he : ∃ (g : BilinearField I M) (hg : IsRiemannian I g) (D : AtlasData hg),
      D.toCoreAtlas = A
  · obtain ⟨g₀,h₀,D₀,hD⟩ := he
    obtain ⟨S,hp,hb⟩ := hS h₀ D₀ hD
    have hh := zero_lt_one.trans_le D₀.one
    refine ⟨D₀.Λ^(3/2:ℝ)*S,by positivity,?_⟩
    intro g hg D hd
    have h₁ : ∀ i, Green.Comparison g (A.chart i) (A.chart i).source D.Λ := by
      rw [← hd]
      exact D.comparison
    have h₂ : ∀ i, Green.Comparison g₀ (A.chart i) (A.chart i).source D₀.Λ := by
      rw [← hD]
      exact D₀.comparison
    exact A.transfer h₁ h₂ D.one D₀.one hb
  · exact ⟨1,one_pos,fun hg D hd => (he ⟨_,hg,D,hd⟩).elim⟩

end Curvature.Weighted.Elliptic
