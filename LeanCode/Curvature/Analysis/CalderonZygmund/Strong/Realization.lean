import Curvature.Analysis.CalderonZygmund.Strong.Pairing

/-!
# Realization of the Riesz and Hessian symbols

For `sc:cz:Lp`, use the bound for a single Riesz transform a
second time on its L² output. The uniform constant b² covers both
families. The extension records compatibility with the actual L²
representative at each exponent.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Elliptic.CZ

def c (p : ℝ) := (b p)^2
def C (p : ℝ) := 12 * c p

theorem b_le_c (p : ℝ) : b p ≤ c p := by
  rw [c,sq]
  exact le_mul_of_one_le_left (zero_le_one.trans (one_le_b _)) (one_le_b _)

theorem one_le_c (p : ℝ) : 1 ≤ c p := (one_le_b p).trans (b_le_c p)

theorem one_le_C (p : ℝ) : 1 ≤ C p :=
  (one_le_c p).trans (le_mul_of_one_le_left (zero_le_one.trans (one_le_c p)) (by norm_num))

namespace Strong

variable {p K : ℝ} {S : L2 →L[ℂ] L2}

theorem R_bound (hp : 1 < p) (h : ∀ v, Estimate (signSymbol v).op p (b p)) (j : Fin 3) :
    Estimate (riesz j) p (c p) :=
  fun f => (riesz_estimate hp h j f).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (b_le_c p)) _)

theorem T_bound (hp : 1 < p) (h : ∀ v, Estimate (signSymbol v).op p (b p)) (i j : Fin 3) :
    Estimate (T i j) p (c p) := by
  intro f
  rw [T_eq_neg_riesz,eLpNorm_congr_ae (Lp.coeFn_neg _),eLpNorm_neg,
    c,ENNReal.ofReal_pow (zero_le_one.trans (one_le_b p)),sq,mul_assoc]
  exact (riesz_estimate hp h i _).trans (mul_le_mul_right (riesz_estimate hp h j _) _)

namespace Estimate
variable [Fact (1 ≤ ENNReal.ofReal p)] (h : Estimate S p K) (hK : 0 ≤ K)

def operator : LP p →L[ℂ] LP p := (h.extend hK).choose

theorem agrees : Agrees S (h.operator hK) := (h.extend hK).choose_spec.1

theorem bound : ‖h.operator hK‖ ≤ K := (h.extend hK).choose_spec.2.1

theorem unique (U : LP p →L[ℂ] LP p) (hu : Agrees S U) : U = h.operator hK :=
  (h.extend hK).choose_spec.2.2 U hu

end Estimate

variable [Fact (1 ≤ ENNReal.ofReal p)]

theorem norm_bound {U : LP p →L[ℂ] LP p} (h : ‖U‖ ≤ K) (f : LP p) :
    ‖U f‖ ≤ K * ‖f‖ :=
  (U.le_opNorm f).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

theorem enorm_bound {U : LP p →L[ℂ] LP p} (h : ‖U‖ ≤ K) (f : LP p) :
    eLpNorm (U f) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal K * ‖f‖ₑ := by
  rw [← Lp.enorm_def,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul ((norm_nonneg U).trans h)]
  exact ENNReal.ofReal_le_ofReal (norm_bound h f)

end Strong
end Curvature.Elliptic.CZ
