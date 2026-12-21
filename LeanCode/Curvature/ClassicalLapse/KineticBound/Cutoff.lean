import Curvature.ClassicalLapse.KineticBound.Local
import Curvature.Hilbert.EndCutoffs
import Curvature.Green.CompactCaps
import Curvature.Green.Comparison.Norm

/-!
# Single-end cutoff costs for the kinetic estimate

Use the same radial function at every time. The comparison constant
is uniform, while compactness and closed tails need only be proved
for the initial metric.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse.Kinetic
open Harmonic (X volumeMeasure laplacian)
open Green (Comparison closedTail endCore endTail)
open Hilbert (ControlledEnds EndProfile)
open Hilbert.EndProfile (standard standard_profile speed)
local notation "I" => 𝓘(ℝ,X)
local notation "S" => 𝓘(ℝ,ℝ)

def gradientCost (Λ : ℝ) := √Λ * speed standard
def shellCost (Λ : ℝ) := 6 * √π * Λ ^ (3/4:ℝ) * gradientCost Λ

theorem gradientCost_nonneg (Λ : ℝ) : 0 ≤ gradientCost Λ :=
  mul_nonneg (Real.sqrt_nonneg _) standard_profile.speed_nonneg

theorem shellCost_nonneg {Λ : ℝ} (h : 1 ≤ Λ) : 0 ≤ shellCost Λ := by
  have hh := zero_le_one.trans h
  exact mul_nonneg (by positivity) (gradientCost_nonneg _)

private theorem ball_cost {L D : ℝ} (hl : 0 < L) (hd : 0 ≤ D) :
    eLpNorm ((ball (0:X) (3*L)).indicator (fun _ => D/L)) 2 volume =
      ENNReal.ofReal (6 * √π * D * √L) := by
  rw [eLpNorm_indicator_const measurableSet_ball (by norm_num) (by simp),
    Real.enorm_of_nonneg (by positivity),ENNReal.toReal_ofNat,
    EuclideanSpace.volume_ball_fin_three,← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  rw [← Real.sqrt_eq_rpow]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  simp only [mul_pow,div_pow,Real.sq_sqrt hl.le,Real.sq_sqrt Real.pi_pos.le]
  field_simp
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] {R Λ L : ℝ}
    {g g₀ : BilinearField I M} {hg : IsRiemannian I g}
    {Φ : OpenPartialHomeomorph M X}

/-- The fixed comparison on the end supplies closed tails, and
completeness at zero supplies compact caps. -/
def ends [ConnectedSpace M] (h₀ : IsRiemannian I g₀) (hcomp : h₀.LengthComplete)
    (hg : IsRiemannian I g) (hΦ : Φ ∈ maximalAtlas I ∞ M)
    (hk : IsCompact Φ.sourceᶜ) (ht : Φ.target = (Weighted.exterior R : Set X))
    (hr : 1 ≤ R) (hΛ₀ : Comparison g₀ Φ Φ.source Λ)
    (hΛ : Comparison g Φ Φ.source Λ) : ControlledEnds hg 1 R Λ := by
  let c := fun _ : Fin 1 => Φ
  have h (s : ℝ) (hs : 2*R ≤ s) :=
    Green.compact_caps h₀ hΦ ht (zero_lt_one.trans_le hr) (show R < s by linarith)
      hΛ₀.one (fun y hy v => (hΛ₀.bound y (Φ.image_source_eq_target.ge hy) v).2)
      (le_refl R) (fun y hy v => (hΛ₀.bound y (Φ.image_source_eq_target.ge (ht.ge hy)) v).1)
      hk hcomp
  refine ⟨hr,hΛ.one,c,fun _ => hΦ,fun _ => ht,
    fun i j hne => False.elim (hne (Subsingleton.elim i j)),fun _ s hs => (h s hs).2.2.1,
    fun s hs => ?_,fun _ => hΛ⟩
  have he : endCore c s = Green.endCap Φ s := by
    ext x
    exact ⟨fun hx hx' => hx (mem_iUnion.mpr ⟨0,hx'⟩),
      fun hx hx' => hx (mem_iUnion.mp hx').choose_spec⟩
  rw [he]
  exact (h s hs).2.1

variable (A : ControlledEnds hg 1 R Λ)

theorem cutoff_point (hL : 2*R ≤ L) (x : M) :
    hg.differentialNorm (A.cutoff standard L) x ≤ gradientCost Λ / L := by
  rw [← Green.LapseEnergy.energy_length hg]
  exact A.cutoff_covector standard_profile hL x

theorem cutoff_off_end (hL : 2*R ≤ L) {x : M} (hx : x ∉ (A.chart 0).source) :
    hg.differentialNorm (A.cutoff standard L) x = 0 := by
  have hn : ¬∃ i, x ∈ (A.chart i).source := by
    rintro ⟨i,hi⟩
    exact hx (Subsingleton.elim i 0 ▸ hi)
  have he := A.one_near standard_profile hL hn
  have hz : mvfderiv I (A.cutoff standard L) x = 0 :=
    (he.mfderiv_eq («I» := I) (I' := S)).trans (mvfderiv_const («I» := I) (1:ℝ))
  rw [← Green.LapseEnergy.energy_length hg,Green.covectorLength,hz,zero_apply,Real.sqrt_zero]

theorem cutoff_outside (hL : 2*R ≤ L) {y : X} (hy : y ∈ (A.chart 0).target)
    (ho : y ∉ ball (0:X) (3*L)) :
    hg.differentialNorm (A.cutoff standard L) ((A.chart 0).symm y) = 0 := by
  have hl : 0 < L := by linarith [A.radius]
  have hr : 2 * L < ‖y‖ := by
    rw [mem_ball_zero_iff,not_lt] at ho
    linarith
  have he : A.cutoff standard L =ᶠ[𝓝 ((A.chart 0).symm y)] fun _ => 0 := by
    have hm : (A.chart 0).symm y ∈ endTail (A.chart 0) (2*L) :=
      ⟨(A.chart 0).map_target hy,show 2*L < ‖A.chart 0 ((A.chart 0).symm y)‖ by
        rwa [(A.chart 0).right_inv hy]⟩
    filter_upwards [(Green.endTail_open _ _).eventually_mem hm] with x hx
    rw [A.on_end standard L 0 hx.1]
    exact standard_profile.zero _ ((le_div_iff₀ hl).mpr (le_of_lt hx.2))
  have hz : mvfderiv I (A.cutoff standard L) ((A.chart 0).symm y) = 0 :=
    (he.mfderiv_eq («I» := I) (I' := S)).trans (mvfderiv_const («I» := I) (0:ℝ))
  rw [← Green.LapseEnergy.energy_length hg,Green.covectorLength,hz,zero_apply,Real.sqrt_zero]

variable [MeasurableSpace M] [BorelSpace M]

theorem cutoff_two (hL : 2*R ≤ L) :
    eLpNorm (hg.differentialNorm (A.cutoff standard L)) 2 (volumeMeasure hg) ≤
      ENNReal.ofReal (shellCost Λ * √L) := by
  let f := hg.differentialNorm (A.cutoff standard L)
  let U := (A.chart 0).source
  have hf : U.indicator f = f := indicator_eq_self.mpr (Function.support_subset_iff'.mpr fun _ hx => cutoff_off_end A hL hx)
  have hl : 0 < L := by linarith [A.radius]
  have hc := zero_le_one.trans A.one
  have hd := gradientCost_nonneg Λ
  have he := ((A.comparison 0).scalar hg (A.atlas 0)
    (A.chart 0).open_source.measurableSet.nullMeasurableSet f 2).1
  rw [(A.chart 0).image_source_eq_target,ENNReal.toReal_ofNat,
    show (2:ℝ)*2 = 4 by norm_num] at he
  have hm : eLpNorm (f ∘ (A.chart 0).symm) 2 (volume.restrict (A.chart 0).target) ≤
      ENNReal.ofReal (6 * √π * gradientCost Λ * √L) := by
    rw [← ball_cost hl hd]
    refine le_trans ?_ (eLpNorm_mono_measure _ (Measure.restrict_le_self (s := (A.chart 0).target)))
    apply eLpNorm_mono_ae
    filter_upwards [ae_restrict_mem (A.chart 0).open_target.measurableSet] with y hy
    rw [Function.comp_apply,Real.norm_of_nonneg (show 0 ≤ f _ from hg.differentialNorm_nonneg _ _)]
    by_cases h : y ∈ ball (0:X) (3*L)
    · rw [indicator_of_mem h,Real.norm_of_nonneg (div_nonneg hd hl.le)]
      exact cutoff_point A hL _
    rw [indicator_of_notMem h,norm_zero]
    exact (cutoff_outside A hL hy h).le
  change eLpNorm f 2 _ ≤ _
  rw [← hf,eLpNorm_indicator_eq_eLpNorm_restrict (A.chart 0).open_source.measurableSet]
  refine he.trans ((mul_le_mul_right hm _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity),shellCost]
  exact congrArg ENNReal.ofReal (by ring)

end Curvature.ClassicalLapse.Kinetic
