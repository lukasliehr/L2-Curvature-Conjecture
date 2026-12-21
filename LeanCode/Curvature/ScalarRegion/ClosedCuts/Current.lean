import Curvature.ScalarRegion.ClosedCuts.Germs
import Curvature.Bel.Balance.Initial

/-!
# Weighted current and divergence on both caps

Lemma 124.6 (`st:fm187-1:closed-scalar-cuts`). A single Euclidean
extension of the weighted vector agrees to first order with the local
metric and vector representatives. The bulk term keeps its sign.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion.CutData
open Bel Chart

variable (R : CutData) {P : ChartPoint → row} {p : ChartPoint}

def current (P : ChartPoint → row) (p : ChartPoint) := -(R.g p).inverse (P p)

def div (Y : ChartPoint → ChartPoint) (p : ChartPoint) :=
  ∑ a, Region.basis.dualBasis a (Region.D R.O R.g Y p (Region.basis a))

theorem current_pair (hp : p ∈ R.O) (P : ChartPoint → row) (X : ChartPoint) :
    R.g p (R.current P p) X = -P p X := by
  rw [current,map_neg,neg_apply,(R.invertible hp).self_apply_inverse]

theorem current_time (hp : p ∈ R.O) (P : ChartPoint → row) :
    (R.current P p).1 = P p (R.T p) / R.n p := by
  have h := R.current_pair hp P (R.T p)
  rw [R.symm hp,R.normal p hp,neg_mul,neg_inj] at h
  exact (eq_div_iff (R.lapse p hp).ne').mpr ((mul_comm _ _).trans h)

def weighted (P : ChartPoint → row) (p : ChartPoint) := R.density p • R.current P p

theorem current_germ (hp : p ∈ R.O) (hP : Germ R.O p P) : Germ R.O p (R.current P) :=
  Germ.neg (Germ.apply (R.smooth_inverse p hp) hP)

theorem divergence_extension (hp : p ∈ R.O) (hP : Germ R.O p P)
    {V : ChartPoint → ChartPoint} (hV : ContDiff ℝ ∞ V)
    {A : Set ChartPoint} (hoA : IsOpen A) (ha : p ∈ A) (he : EqOn V (R.weighted P) (A ∩ R.O)) :
    Cuts.divergence V p = R.density p * R.div (R.current P) p := by
  obtain ⟨U,G,hu,hG,hg⟩ := R.metric p hp
  obtain ⟨Y,W,ho,hw,hY,hy⟩ := R.current_germ hp hP
  have hd := ChartSmooth.derivative_eq R.unique hG.isOpen hG.smooth hg hp hu
  have hd' := ChartSmooth.derivative_eq R.unique ho hY hy hp hw
  have hw' : ContDiffOn ℝ ∞ (fun q => Region.metricWeight G q • Y q) (U ∩ W) :=
    ((Region.weight_smooth hG).mono inter_subset_left).smul (hY.mono inter_subset_right)
  have he' : EqOn (fun q => Region.metricWeight G q • Y q) (R.weighted P) (R.O ∩ (U ∩ W)) := by
    intro q hq
    dsimp only [density,Region.metricWeight,weighted]
    rw [hg ⟨hq.1,hq.2.1⟩,hy ⟨hq.1,hq.2.2⟩]
  have hwgt := ChartSmooth.derivative_eq R.unique (hG.isOpen.inter ho) hw' he' hp ⟨hu,hw⟩
  have hV' := ChartSmooth.derivative_eq R.unique hoA hV.contDiffOn
    (fun _ hx => he ⟨hx.2,hx.1⟩) hp ha
  have heq : Cuts.divergence V p = Cuts.divergence (fun q => Region.metricWeight G q • Y q) p := by
    rw [Cuts.divergence,Cuts.divergence,← hV',hwgt]
  have hΓ (u v : ChartPoint) : Region.connection R.O R.g p u v = christoffel G p u v := by
    rw [Region.connection,hd,← hg ⟨hp,hu⟩]
    rfl
  have hm : R.density p = Region.metricWeight G p := by
    rw [density,Region.metricWeight,Region.metricWeight,hg ⟨hp,hu⟩]
  rw [heq, Region.divergence_weight hG hu
    ((hY.contDiffAt (ho.mem_nhds hw)).differentiableAt (by simp)), hm]
  simp only [div,Region.D,hd',hΓ,hy ⟨hp,hw⟩]

structure Extension (P : ChartPoint → row) where
  V : ChartPoint → ChartPoint
  smooth : ContDiff ℝ ∞ V
  value : ∀ p ∈ R.Ω, V p = R.weighted P p
  divergence : ∀ p ∈ R.Ω, Cuts.divergence V p = R.density p * R.div (R.current P) p

theorem extension (hP : ∀ p ∈ R.Ω, Germ R.O p P) : Nonempty (R.Extension P) := by
  have hs : R.Ω ⊆ univ ∩ R.O := fun _ h => ⟨mem_univ _,h.1⟩
  obtain ⟨U,V,ho,hu,_,hV,he⟩ := compact_extension isOpen_univ R.compact hs (G := R.weighted P)
    (fun p hp => by
      obtain ⟨g,D,hD,hd,hg,he⟩ := Germ.smul (R.smooth_density p hp.1)
        (R.current_germ hp.1 (hP p hp))
      exact ⟨D,hD,hd,subset_univ _,g,hg,fun _ hx => he ⟨hx.2,hx.1⟩⟩)
  exact ⟨⟨V,hV,fun _ hp => he ⟨hu hp,hp.1⟩,
    fun _ hp => R.divergence_extension hp.1 (hP _ hp) hV ho (hu hp) he⟩⟩

namespace Extension

variable {R : CutData} (A : R.Extension P) {K : Set ChartPoint}

include A in
theorem continuous_div : ContinuousOn (R.div (R.current P)) R.Ω := by
  refine ((Cuts.divergence_continuous isOpen_univ A.smooth.contDiffOn).mono
    (subset_univ R.Ω) |>.div (R.smooth_density.smoothOn.continuousOn.mono
      (show R.Ω ⊆ R.O from fun _ h => h.1)) (fun _ h => (R.density_pos h.1).ne')).congr
        fun p hp => ?_
  rw [Pi.div_apply,A.divergence p hp,mul_div_cancel_left₀ _ (R.density_pos hp.1).ne']

include A in
theorem bulk (hk : IsCompact K) (hs : K ⊆ R.Ω) :
    (∫ p in K, Cuts.divergence A.V p) = ∫ p in K, R.div (R.current P) p ∂R.dV := by
  have ho : K ⊆ R.O := fun _ h => (hs h).1
  have hw := (R.smooth_density.smoothOn.continuousOn.mono ho).aemeasurable
    (μ := (volume : Measure ChartPoint)) hk.measurableSet
  rw [dV,restrict_withDensity hk.measurableSet,Measure.restrict_restrict_of_subset ho,
    integral_withDensity_eq_integral_toReal_smul₀ hw.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun hk.measurableSet fun p hp => ?_
  rw [A.divergence p (hs hp),ENNReal.toReal_ofReal (R.density_pos (ho hp)).le,smul_eq_mul]

end Extension
end Curvature.ScalarRegion.CutData
