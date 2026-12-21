import Curvature.ClassicalLapse.KineticBound.Cutoff
import Curvature.ClassicalLapse.KineticBound.Variation

/-!
# Sharp kinetic growth from localized inequalities

Choose radii tending to infinity. The unweighted second norm appears
on the right only at the initial time. At each later time the full
norm, possibly infinite before this argument, is controlled by Fatou.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse.Kinetic

open Harmonic (X volumeMeasure)
open Hilbert (ControlledEnds)
open Hilbert.EndProfile (standard standard_profile)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {d R Λ a : ℝ} (A : ControlledEnds hg 1 R Λ) {f v : ℝ → M → ℝ}

def error (Λ L : ℝ) := 8 * gradientCost Λ * shellCost Λ / √L

theorem error_nonneg {L : ℝ} (h : 1 ≤ Λ) : 0 ≤ error Λ L :=
  div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (gradientCost_nonneg Λ))
    (shellCost_nonneg h)) (Real.sqrt_nonneg _)

private theorem weighted_at {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [T2Space Y] {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
    {η : Y → ℝ} {w v : ℝ → Y → ℝ}
    (hη : Continuous η) (hk : HasCompactSupport η) (hp : ∀ x, η x ∈ Icc (0:ℝ) 1)
    (hd : 0 ≤ d) (ha : 0 ≤ a)
    (hf : ∀ t ∈ Icc 0 d, Continuous (w t))
    (hc : ContinuousOn (fun z : ℝ × Y => w z.1 z.2 ^ 2) (Icc 0 d ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 d ×ˢ univ))
    (he : ∀ t ∈ Icc 0 d, ∀ x, HasDerivWithinAt (fun s => w s x ^ 2) (v t x) (Icc 0 d) t)
    (hi : eLpNorm (w 0) 2 μ < ⊤)
    (hb : ∀ t ∈ Icc 0 d, |∫ x, η x ^ 4 * v t x ∂μ| ≤
      2 * (eLpNorm (fun x => η x ^ 2 * w t x) 2 μ).toReal * a) :
    eLpNorm (fun x => η x ^ 2 * w d x) 2 μ ≤ ENNReal.ofReal ((eLpNorm (w 0) 2 μ).toReal + d*a) := by
  have hk₂ : HasCompactSupport (fun x => η x ^ 2) := hk.comp_left (g := fun r : ℝ => r ^ 2) (by norm_num)
  have hm (t) (ht : t ∈ Icc 0 d) : MemLp (fun x => η x ^ 2 * w t x) 2 μ :=
    ((hη.pow 2).mul (hf t ht)).memLp_of_hasCompactSupport
      (hk₂.mul_right (f' := w t))
  have hs : ∀ t ∈ Icc 0 d, √(energy μ η w t) =
      (eLpNorm (fun x => η x ^ 2 * w t x) 2 μ).toReal := fun t h => root_eq (hm t h)
  have h₁ : ∀ t ∈ Icc 0 d, |∫ x, η x ^ 4 * v t x ∂μ| ≤ 2 * √(energy μ η w t) * a := by
    intro t h
    rw [hs t h]
    exact hb t h
  have hu := growth (E := energy μ η w)
    (G := fun t => ∫ x, η x ^ 4 * v t x ∂μ) hd ha
    (fun t _ => integral_nonneg fun x => sq_nonneg (η x ^ 2 * w t x))
    (fun t h => variation (μ := μ) (d := d) (f := w) (g := v) hη hk hc hv he h) h₁
  rw [hs d (right_mem_Icc.mpr hd),hs 0 (left_mem_Icc.mpr hd)] at hu
  have h₀ : eLpNorm (fun x => η x ^ 2 * w 0 x) 2 μ ≤ eLpNorm (w 0) 2 μ := by
    refine eLpNorm_mono fun x => ?_
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hp x).1 (hp x).2)
  apply (ENNReal.le_ofReal_iff_toReal_le (hm d (right_mem_Icc.mpr hd)).2.ne
    (add_nonneg ENNReal.toReal_nonneg (mul_nonneg hd ha))).mpr
  exact hu.trans (add_le_add (ENNReal.toReal_mono hi.ne h₀) le_rfl)

theorem weighted_growth (hd : 0 ≤ d) (ha : 0 ≤ a)
    (hf : ∀ t ∈ Icc 0 d, Continuous (f t))
    (hc : ContinuousOn (fun z : ℝ × M => f z.1 z.2 ^ 2) (Icc 0 d ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 d ×ˢ univ))
    (he : ∀ t ∈ Icc 0 d, ∀ x, HasDerivWithinAt (fun s => f s x ^ 2) (v t x) (Icc 0 d) t)
    (hi : eLpNorm (f 0) 2 (volumeMeasure hg) < ⊤)
    (hb : ∀ L, 2*R ≤ L → ∀ t ∈ Icc 0 d,
      |∫ x, A.cutoff standard L x ^ 4 * v t x ∂volumeMeasure hg| ≤
        2 * (eLpNorm (fun x => A.cutoff standard L x ^ 2 * f t x) 2 (volumeMeasure hg)).toReal *
          (a + error Λ L)) :
    eLpNorm (f d) 2 (volumeMeasure hg) ≤
      ENNReal.ofReal ((eLpNorm (f 0) 2 (volumeMeasure hg)).toReal + d*a) := by
  letI : IsLocallyFiniteMeasure (volumeMeasure hg) :=
    (hg.volumeMeasure_properties (EuclideanSpace.basisFun (Fin 3) ℝ)).1
  let μ := volumeMeasure hg
  let L (j : ℕ) := 2*R + j
  let η (j : ℕ) := A.cutoff standard (L j)
  let B (j : ℕ) := (eLpNorm (f 0) 2 μ).toReal + d*(a + error Λ (L j))
  have hr (j) : 2*R ≤ L j := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hl : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_left
      (show 0 ≤ 2*R by linarith [A.radius])) tendsto_natCast_atTop_atTop
  have hη (j) : Continuous (η j) := (A.cutoff_smooth standard_profile (hr j)).continuous
  have hk (j) : HasCompactSupport (η j) := A.cutoff_compact standard_profile (hr j)
  have ht : Tendsto (fun j => error Λ (L j)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hl)
  have hB : Tendsto B atTop (𝓝 ((eLpNorm (f 0) 2 μ).toReal + d*a)) := by
    simpa [B] using (((ht.const_add a).const_mul d).const_add (eLpNorm (f 0) 2 μ).toReal)
  have hm (j) : AEStronglyMeasurable (fun x => η j x ^ 2 * f d x) μ :=
    (((hη j).pow 2).mul (hf d (right_mem_Icc.mpr hd))).aestronglyMeasurable
  refine remove (μ := μ) (B := B) (f := f d) (η := η) hm
    (fun x => hl.eventually (A.cutoff_eventually standard_profile x)) ?_ hB
  exact fun j => weighted_at (μ := volumeMeasure hg) (hη j) (hk j)
    (A.cutoff_range standard_profile (L j)) hd (add_nonneg ha (error_nonneg A.one))
    hf hc hv he hi (hb (L j) (hr j))

end Curvature.ClassicalLapse.Kinetic
