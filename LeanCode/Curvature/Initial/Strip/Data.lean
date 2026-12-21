import Curvature.Initial.Annulus.Preparation
import Curvature.Initial.Annulus.Defects
import Curvature.Initial.Annulus.Auxiliary.Geometric.Partials

/-!
# The two size cases for the fixed normalized preparation

Theorem 53.32 (`st:PI-regx:forced-strip:theorem`), steps 2 and 3.
Continuity turns the vanishing essential and integral norms into
pointwise equalities. At positive size, keep the same cutoff input
and enlarge the preparation constant only after checking its
threshold at the larger value.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.Strip

open Extension.Classical (Choices Setup)
open Parabolic.Graph (Ambient)

variable {c : Choices} {A : Setup c} {p : Annulus.Parameters A}
    {D : Annulus.CutoffInput p} {CD C₀ : ℝ} {T : ℕ → ℝ}

theorem zero (hd : Annulus.Defects.Conclusion D CD T) (hz : D.d.η.toReal = 0) :
    D.g = (fun _ => 1) ∧ D.k = (fun _ => 0) := by
  have h := hd.low
  rw [hz,mul_zero] at h
  have hg : Annulus.Preparation.sup D.g ≤ ENNReal.ofReal 0 :=
    (le_add_self.trans (le_self_add.trans le_self_add)).trans h
  have hk : Annulus.cartesianNorm D.g D.k ≤ ENNReal.ofReal 0 :=
    (le_add_self.trans le_self_add).trans h
  have hb := (Annulus.Auxiliary.Geometric.cartesian D.smooth_metric D.smooth_second hk).1
  have hn : eLpNorm (fun x => ‖D.k x‖) 2 volume = 0 := by
    rw [eLpNorm_norm]
    exact le_antisymm (hb.trans_eq ENNReal.ofReal_zero) zero_le
  have hc : Continuous (fun x => ‖D.k x‖) := D.smooth_second.continuous.norm
  have he : (fun x => ‖D.k x‖) =ᵐ[volume] (fun _ => (0:ℝ)) :=
    (eLpNorm_eq_zero_iff hc.aestronglyMeasurable (by norm_num : (2:ℝ≥0∞) ≠ 0)).mp hn
  refine ⟨funext fun x => sub_eq_zero.mp (norm_le_zero_iff.mp
    (Annulus.Preparation.sup_bound D.smooth_metric le_rfl hg x)),?_⟩
  exact funext fun x => norm_eq_zero.mp (congrFun (Measure.eq_of_ae_eq he hc continuous_const) x)

theorem prepared (hd : Annulus.Defects.Conclusion D CD T) (hc : 1 ≤ CD) (hc₀ : √2*CD ≤ C₀)
    (hp : 0 < D.d.η.toReal) (hu : D.d.η.toReal ≤ 1)
    (ht : 3*C₀*D.d.η.toReal ≤ Parabolic.Continuation.Threshold.ε) :
    Continuity.Prepared C₀ D.d.η.toReal D.g D.k := by
  have hm := mul_le_mul_of_nonneg_right hc₀ hp.le
  have hs : D.d.η.toReal ≤ Parabolic.Continuation.Threshold.ε / (3*√2*CD) := by
    have hc' := zero_lt_one.trans_le hc
    rw [le_div_iff₀' (by positivity),mul_assoc 3, mul_assoc 3]
    rw [mul_assoc] at ht
    exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 3)).trans ht
  obtain ⟨_,_,h⟩ := Annulus.normalized_preparation p hc
  have H := (h D hp (le_min hu hs) hd.preparation).1
  exact ⟨H.toData,H.constant.trans hc₀,hp,hu,ht,fun x i j => (H.component x i j).trans hm,
    H.ordered.trans (ENNReal.ofReal_le_ofReal hm),H.geometric.trans (ENNReal.ofReal_le_ofReal hm)⟩

end Curvature.Initial.Strip
