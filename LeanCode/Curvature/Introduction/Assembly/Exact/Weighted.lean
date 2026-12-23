import Curvature.Introduction.Assembly.Exact.Decay
import Curvature.Restart.EndAtlas.Coordinates
import Curvature.Restart.EndAtlas.Shell
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The decay test implies asymptotic flatness

For `st:ff001-1:exact`, the squared terms of both weighted sums are
integrable powers of the Euclidean radius. A radial change of the far
tail gives an end chart onto the exterior of the unit ball. Only a
compact shell is affected, where the smooth fields are bounded.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature
open Harmonic (X metricMatrix)
open Weighted hiding X
open Extension.Classical (classicalPartial)
open RicciCoordinates (Mat)

local notation "I" => 𝓘(ℝ,X)

namespace DecayTest

theorem weight_le {x : X} (hx : 1 ≤ ‖x‖) : weight x ≤ √2 * ‖x‖ := by
  rw [weight,Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt two_pos.le]
  linarith [one_le_pow₀ hx (n := 2)]

theorem norm_rpow_le {x : X} (hx : 1 ≤ ‖x‖) {q : ℝ} (hq : 0 ≤ q) :
    ‖x‖ ^ (-q) ≤ √2 ^ q * weight x ^ (-q) := by
  have hn := zero_lt_one.trans_le hx
  have h := Real.rpow_le_rpow (weight_pos x).le (weight_le hx) hq
  rw [Real.mul_rpow (Real.sqrt_nonneg _) hn.le] at h
  rw [Real.rpow_neg hn.le,Real.rpow_neg (weight_pos x).le,← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos (weight_pos x) q),
    inv_mul_le_iff₀ (Real.rpow_pos_of_pos hn q)]
  exact h.trans_eq (mul_comm _ _)

theorem weight_integrable {p : ℝ} (hp : 3 < p) : Integrable (fun x : X => weight x ^ (-p)) := by
  have h : Integrable (fun x : X => (1 + ‖x‖^2) ^ (-p/2)) :=
    integrable_rpow_neg_one_add_norm_sq (by simpa using hp)
  refine h.congr (.of_forall fun x => ?_)
  change _ = √(1 + ‖x‖^2) ^ (-p)
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity)]
  exact congrArg ((1 + ‖x‖^2) ^ ·) (by ring)

/-- Pointwise decay of the classical derivatives beyond the critical
rate gives membership in the weighted exterior class. -/
theorem memWeighted {f : X → Mat 3} {r p δ B : ℝ} {m : ℕ} (hr : 1 ≤ r)
    (hf : ContDiffOn ℝ ∞ f (exterior r)) (hp : 0 ≤ p) (hδ : -δ < p) (hB : 0 ≤ B)
    (hb : ∀ α : Index, degree α ≤ m → ∀ x ∈ exterior r,
      ‖classicalPartial α f x‖ ≤ B * ‖x‖ ^ (-p - degree α)) :
    MemWeighted (exterior r) m δ f := by
  have hs : ContDiffOn ℝ m f (exterior r) :=
    hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)
  refine ⟨classical_localSobolev hs,?_⟩
  suffices h : weightedNorm (exterior r) m δ f ^ 2 < ⊤ from
    (ENNReal.pow_lt_top_iff.mp h).resolve_right two_ne_zero
  rw [weightedNorm_sq,normSq_eq_integral]
  refine ENNReal.sum_lt_top.mpr fun α _ => ?_
  let q := p + degree α.val
  have hq : 0 ≤ q := by positivity
  have hi := ((weight_integrable (p := 3 + 2*(p+δ)) (by linarith)).const_mul
    ((B * √2 ^ q)^2)).restrict (s := (exterior r : Set X))
  refine (lintegral_mono_ae ?_).trans_lt hi.lintegral_lt_top
  filter_upwards [ae_restrict_mem (exterior r).isOpen.measurableSet,
    derivative_classical hs (mem_indices.mp α.property)] with x hx hd
  have hw := weight_pos x
  rw [hd,Mixed.derivs_axis,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hw.le _)]
  apply ENNReal.ofReal_le_ofReal
  have h := (hb α.val (mem_indices.mp α.property) x hx).trans (mul_le_mul_of_nonneg_left
    ((congrArg (‖x‖ ^ ·) (by unfold q; ring)).trans_le
      (norm_rpow_le (hr.trans (le_of_lt hx)) hq)) hB)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2)
    (Real.rpow_nonneg hw.le _)).trans_eq ?_
  rw [show 2 * exponent δ α.val = -(3 + 2*(p+δ)) + (q + q) by
    unfold exponent q; ring,Real.rpow_add hw,Real.rpow_add hw,Real.rpow_neg hw.le q]
  field_simp

open Restart.EndAtlas Restart.EndAtlas.Shell in
/-- Extending the arrays smoothly across the unit sphere reduces the
end integrals to the original exterior. -/
theorem end_finite {a : X → EndChart.Array} {f g : X → Mat 3} {r δ : ℝ} {m : ℕ}
    (ha : ∀ x ∈ exterior 1, ∀ i j, a x (i,j) = g x i j)
    (hg : ContDiffOn ℝ ∞ g (exterior (1/2))) (he : EqOn g f (exterior (r+1+1)))
    (hf : ContDiffOn ℝ ∞ f (exterior r)) (hm : MemWeighted (exterior r) m δ f) :
    Initial.endSquare m δ a < ⊤ := by
  have h : Regular univ (1/2) (fun _ => g) := fun i j =>
    (RicciCoordinates.coord_regular hg i j).comp contDiffOn_snd (fun _ hx => hx.2)
  exact (compare m δ ha he hf).trans_lt (ENNReal.add_lt_top.mpr
    ⟨local_finite h uniqueDiffOn_univ (mem_univ 0) r m δ,ENNReal.pow_lt_top hm.2⟩)

universe u
variable {D : MaximalData.{u}} {m : ℕ} (T : DecayTest D m)

theorem metric_mem {r : ℝ} (hr : T.R ≤ r) :
    MemWeighted (exterior r) 2 (-1/2) (T.G - 1) := by
  have hs : (exterior r : Set X) ⊆ exterior T.R := fun _ hx => hr.trans_lt hx
  exact memWeighted (T.radius.trans hr) ((T.data.metric.sub contDiffOn_const).mono hs)
    T.rate_pos.le (by linarith [T.rate]) T.positive.le
    fun α hα x hx => T.metric α (hα.trans (Nat.le_add_left _ _)) x (hs hx)

theorem second_mem {r : ℝ} (hr : T.R ≤ r) :
    MemWeighted (exterior r) 1 (-3/2) T.Q := by
  have hs : (exterior r : Set X) ⊆ exterior T.R := fun _ hx => hr.trans_lt hx
  refine memWeighted (T.radius.trans hr) (T.data.second.mono hs) (p := 1+T.δ)
    (by linarith [T.rate_pos]) (by linarith [T.rate]) T.positive.le fun α hα x hx => ?_
  rw [neg_add']
  exact T.second α (hα.trans (Nat.le_add_left _ _)) x (hs hx)

include T in
/-- One radial end chart serves both initial fields. -/
theorem asymptoticallyFlat : D.AsymptoticallyFlat := by
  let A := T.tailEnd
  have hr : A.R < T.L + 1 := lt_add_one T.L
  have hR : T.R ≤ T.L + 1 := T.R_lt.le.trans (le_of_lt hr)
  let Ψ : Restart.EndAtlas.Change (T.L+1+1) := .radial (by linarith [T.one_lt])
  let c := A.chart hr Ψ
  have hs : (exterior (T.L+1) : Set X) ⊆ exterior T.R := fun _ hx => hR.trans_lt hx
  have hw := Development.EndCurvature.chart_data D.metric (A.wide_atlas Ψ) D.k_regular
  rw [A.wide_target hr Ψ] at hw
  refine ⟨c,(Initial.mem_end_iff (c.metricArray_smooth D.metric)).mpr ?_,
    (Initial.mem_end_iff (c.array_smooth D.regular)).mpr ?_⟩
  · refine end_finite (g := metricMatrix (A.wideChart Ψ) D.g - 1) (f := T.G - 1) ?_
      (hw.metric.sub contDiffOn_const) ?_ ((T.data.metric.sub contDiffOn_const).mono hs)
      (T.metric_mem hR)
    · intro x hx i j
      rw [EndChart.metricArray_apply,Pi.sub_apply,Pi.one_apply,Matrix.sub_apply,
        Matrix.one_apply,← A.matrix_wide hr Ψ _ hx]
      rfl
    · intro x hx
      exact congrArg (· - 1) (A.matrix_fixed hr Ψ D.g hx)
  · refine end_finite (g := metricMatrix (A.wideChart Ψ) D.k) (f := T.Q) ?_ hw.second
      (A.matrix_fixed hr Ψ D.k) (T.data.second.mono hs) (T.second_mem hR)
    intro x hx i j
    rw [EndChart.array_apply,← A.matrix_wide hr Ψ _ hx]
    rfl

end DecayTest
end Curvature
