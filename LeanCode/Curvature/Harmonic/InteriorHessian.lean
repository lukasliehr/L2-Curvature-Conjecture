import Curvature.Harmonic.InteriorHessian.Matrix
import Curvature.Analysis.RadialCutoff

/-!
# Interior H² estimate for a small perturbation of the Laplacian

Lemma 17.16 (`sc:harmonic:interior-H2`). The constant depends only on
the radius gap, including when the target consists of further derivative
arrays. Measurability and the Frobenius bound suffice without symmetry.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.InteriorHessian

open Sobolev Extension.Ball.Density
open Sobolev.Ball (region size size_nonneg size_congr size_sum)
open Elliptic.DifferenceQuotient (size_add)
open RadialCutoff (c₀ c₀_ge η)

variable {E : Type*} [NormedAddCommGroup E] {Ω : Opens (Domain 3)}
    {w : Domain 3 → E} {G : Domain 3 → Gradient 3 E} {T : Domain 3 → Hessian 3 E}
    {a : Domain 3 → Matrix (Fin 3) (Fin 3) ℝ} {c : Domain 3} {r R : ℝ}

/-- Identify the supplied weak arrays with the derivatives used in the cutoff rule. -/
theorem ordered_agree [NormedSpace ℝ E] [CompleteSpace E]
    (hw : ContDiffOn ℝ ∞ w Ω) (h : OrderedData Ω 2 2 w G T) :
    G =ᵐ[volume.restrict (Ω : Set (Domain 3))] D₁ w ∧
    T =ᵐ[volume.restrict (Ω : Set (Domain 3))] D₂ w := by
  have hg (i : Fin 3) := ((h.gradient (by decide)).2 i).unique
    (hasWeakDeriv_of_contDiffOn (hw.of_le (by simp)) (axis i))
  have ht (i j : Fin 3) := (h.hessian le_rfl i j).unique
    (directional_weak (m := 2) (hw.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
      (by simp))
  constructor
  · filter_upwards [ae_all_iff.mpr hg] with x hx using PiLp.ext fun i => hx i
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
      ae_all_iff.mpr fun i => ae_all_iff.mpr (ht i)] with x hx he
    exact PiLp.ext fun i => PiLp.ext fun j => (he i j).trans
      (H_apply (hw.contDiffAt (Ω.isOpen.mem_nhds hx)) (axis i) (axis j))

private theorem integrate {F V : Domain 3 → E} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : MemLp F 2 (volume.restrict (Ω : Set (Domain 3))))
    (hG : MemLp G 2 (volume.restrict (Ω : Set (Domain 3))))
    (hw : MemLp w 2 (volume.restrict (Ω : Set (Domain 3))))
    (hp : ∀ᵐ x ∂volume.restrict (Ω : Set (Domain 3)),
      ‖V x‖ ≤ ‖F x‖ + A * ‖G x‖ + B * ‖w x‖) :
    size Ω V ≤ size Ω F + A * size Ω G + B * size Ω w := by
  have h₁ := hF.norm.add (hG.norm.const_smul A)
  have h₂ := h₁.add (hw.norm.const_smul B)
  refine (ENNReal.toReal_mono h₂.2.ne (eLpNorm_mono_ae_real hp)).trans ?_
  refine (size_add h₁ (hw.norm.const_smul B)).trans ?_
  refine (add_le_add (size_add hF.norm (hG.norm.const_smul A)) le_rfl).trans_eq ?_
  simp only [Elliptic.DifferenceQuotient.size, size, eLpNorm_norm, eLpNorm_const_smul,
    ENNReal.toReal_mul, Real.enorm_of_nonneg hA, Real.enorm_of_nonneg hB,
    ENNReal.toReal_ofReal hA, ENNReal.toReal_ofReal hB]

/-- Twice the maximum of the three coefficients in the localized estimate. -/
def constant (d : ℝ) : ℝ := 2 * max 1 (max (6 * (c₀ * d⁻¹)) (3 * (c₀ * (d⁻¹)^2)))

theorem constant_pos (d : ℝ) : 0 < constant d :=
  mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

private theorem collect {d L F G W : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G) (hW : 0 ≤ W)
    (hb : L ≤ 2 * (F + 6 * (c₀ * d⁻¹) * G + 3 * (c₀ * (d⁻¹)^2) * W)) :
    L ≤ constant d * (F + (W + G)) := by
  let M := max 1 (max (6 * (c₀ * d⁻¹)) (3 * (c₀ * (d⁻¹)^2)))
  have h₁ : 1 ≤ M := le_max_left _ _
  have h₂ : 6 * (c₀ * d⁻¹) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : 3 * (c₀ * (d⁻¹)^2) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine hb.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (le_mul_of_one_le_left hF h₁) (mul_le_mul_of_nonneg_right h₂ hG))
    (mul_le_mul_of_nonneg_right h₃ hW)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  change _ = 2 * M * (F + (W + G))
  ring

/-- `sc:harmonic:interior-H2`. The two norms at orders zero and one are added.
The estimate holds for every real Hilbert target, in particular every
Euclidean array of any finite number of components. -/
theorem estimate [InnerProductSpace ℝ E] [CompleteSpace E]
    (hr : 0 < r) (hrR : r < R)
    (hm : ∀ i j, AEMeasurable (fun x => a x i j) (volume.restrict (ball c R)))
    (ha : ∀ᵐ x ∂volume.restrict (ball c R), ‖a x - 1‖ ≤ 1 / 2)
    (hw : ContDiffOn ℝ ∞ w (ball c R)) (h : OrderedData (region c R) 2 2 w G T) :
    MemLp (fun x => contract (a x) (T x)) 2 (volume.restrict (ball c R)) ∧
    size (region c r) T ≤ constant (R-r) *
      (size (region c R) (fun x => contract (a x) (T x)) +
        (orderedSize (region c R) 1 2 w G T).toReal) := by
  obtain ⟨hη, hk, hs, hI, h₁, hb⟩ := radial_cutoff (Or.inr rfl) c hr hrR
  let v := η c r R • w
  have hvs : tsupport v ⊆ ball c R := (tsupport_smul_subset_left _ _).trans hs
  have hvk : HasCompactSupport v := hk.smul_right
  have hv : ContDiff ℝ ∞ v := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ ball c R
    · exact hη.contDiffAt.smul (hw.contDiffAt (isOpen_ball.mem_nhds hx))
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hvs h)))
  have hv₂ : MemLp (D₂ v) 2 (volume.restrict (ball c R)) :=
    (D₂_continuous hv).memLp_of_hasCompactSupport (D₂_compact hvk)
  obtain ⟨hg, ht⟩ := ordered_agree hw h
  have hμ := Measure.restrict_mono_set (volume : Measure (Domain 3)) (ball_subset_ball (x := c) hrR.le)
  have he : T =ᵐ[volume.restrict (ball c r)] D₂ v := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ht.filter_mono (ae_mono hμ)] with x hx hx'
    refine hx'.trans (D₂_germ ?_)
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact (show v y = w y by rw [show v y = η c r R y • w y from rfl, h₁ hy, one_smul]).symm
  have hlow : size (region c r) T ≤ size (region c R) (D₂ v) := by
    rw [size_congr he]
    exact ENNReal.toReal_mono hv₂.2.ne (eLpNorm_mono_measure _ hμ)
  have hF := contract_memLp hm ha h.second
  have hH : OrderedData (region c R) 1 2 w G T :=
    ⟨h.value, h.first, h.second, fun _ => h.gradient (by decide), fun _ => h.hessian le_rfl⟩
  refine ⟨hF, ?_⟩
  rw [size_sum hH, if_pos le_rfl, if_neg (by decide : ¬2 ≤ 1), add_zero]
  have hc := zero_lt_one.trans_le c₀_ge
  have hd := sub_pos.mpr hrR
  apply collect (size_nonneg _ _) (size_nonneg _ _) (size_nonneg _ _)
  refine hlow.trans ((compact_estimate (Ω := region c R) hm ha hv hvk hvs).trans
    (mul_le_mul_of_nonneg_left (integrate (Ω := region c R) (by positivity) (by positivity)
      hF h.first h.value ?_) (by norm_num)))
  filter_upwards [ha, hg, ht, ae_restrict_mem measurableSet_ball] with x hx hxG hxT hxR
  rw [hxG, hxT]
  have hp := product_bound hx hη.contDiffAt (hw.contDiffAt (isOpen_ball.mem_nhds hxR)) (hI x)
  exact hp.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb x).1 (by norm_num))
      (norm_nonneg _)))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb x).2 (by norm_num))
      (norm_nonneg _)))

section Matrix

open RicciCoordinates (Mat)

/-- Metric differences in `sc:harmonic:strong-fixed-chart` use the
principal part of the coordinate Ricci equation. -/
theorem matrix_estimate {w : Domain 3 → Mat 3} {G : Domain 3 → Gradient 3 (Mat 3)}
    {T : Domain 3 → Hessian 3 (Mat 3)}
    (hr : 0 < r) (hrR : r < R)
    (hm : ∀ i j, AEMeasurable (fun x => a x i j) (volume.restrict (ball c R)))
    (ha : ∀ᵐ x ∂volume.restrict (ball c R), ‖a x - 1‖ ≤ 1 / 2)
    (hw : ContDiffOn ℝ ∞ w (ball c R)) (h : OrderedData (region c R) 2 2 w G T) :
    size (region c r) T ≤ constant (R-r) *
      (size (region c R) (fun x => Matrix.of (RicciCoordinates.principal (a x)
        (fun i j => T x i j))) + (orderedSize (region c R) 1 2 w G T).toReal) := by
  letI := frobeniusInner 3
  simpa only [contract_principal] using (estimate hr hrR hm ha hw h).2

end Matrix

end Curvature.Harmonic.InteriorHessian
