import Curvature.Analysis.CalderonZygmund.Strong.Array
import Curvature.Analysis.CalderonZygmund.Interpolation

/-!
# Strong Lᵖ estimates for Riesz and Hessian multipliers

Part 3, Theorem 11.20 (`sc:cz:Lp`). All exponents are real and
finite. The two operator families use the same normalized transforms
and have unique restrictions on every intersection. Their joint
bound is 12b², with no change of the Euclidean pointwise norm.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Elliptic.CZ

variable {p q : ℝ}

theorem R_estimate (hp : 1 < p) (j : Fin 3) : Strong.Estimate (riesz j) p (c p) :=
  Strong.R_bound hp (sign_bound hp) j

theorem T_estimate (hp : 1 < p) (i j : Fin 3) : Strong.Estimate (T i j) p (c p) :=
  Strong.T_bound hp (sign_bound hp) i j

variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hp : 1 < p) (hq : 1 < q) (i j : Fin 3)

def Tlp : LP p →L[ℂ] LP p :=
  (T_estimate hp i j).operator (zero_le_one.trans (one_le_c p))

def Rlp : LP p →L[ℂ] LP p :=
  (R_estimate hp j).operator (zero_le_one.trans (one_le_c p))

theorem Tlp_ae : Strong.Agrees (T i j) (Tlp hp i j) :=
  (T_estimate hp i j).agrees _

theorem Rlp_ae : Strong.Agrees (riesz j) (Rlp hp j) :=
  (R_estimate hp j).agrees _

theorem Tlp_unique (U : LP p →L[ℂ] LP p) (hu : Strong.Agrees (T i j) U) : U = Tlp hp i j :=
  (T_estimate hp i j).unique _ U hu

theorem Rlp_unique (U : LP p →L[ℂ] LP p) (hu : Strong.Agrees (riesz j) U) : U = Rlp hp j :=
  (R_estimate hp j).unique _ U hu

theorem Tlp_norm : ‖Tlp hp i j‖ ≤ c p := (T_estimate hp i j).bound _
theorem Rlp_norm : ‖Rlp hp j‖ ≤ c p := (R_estimate hp j).bound _

theorem Tlp_le (f : LP p) : ‖Tlp hp i j f‖ ≤ c p * ‖f‖ :=
  Strong.norm_bound (Tlp_norm hp i j) f

theorem Rlp_le (f : LP p) : ‖Rlp hp j f‖ ≤ c p * ‖f‖ :=
  Strong.norm_bound (Rlp_norm hp j) f

theorem Tlp_agreement {f : LP p} {g : LP q} (he : ⇑f =ᵐ[volume] g) :
    ⇑(Tlp hp i j f) =ᵐ[volume] Tlp hq i j g :=
  Strong.agreement (Tlp_ae hp i j) (Tlp_ae hq i j) he

theorem Rlp_agreement {f : LP p} {g : LP q} (he : ⇑f =ᵐ[volume] g) :
    ⇑(Rlp hp j f) =ᵐ[volume] Rlp hq j g :=
  Strong.agreement (Rlp_ae hp j) (Rlp_ae hq j) he

theorem strong_p (f : LP p) :
    eLpNorm (pack (fun i j => Tlp hp i j f)) (ENNReal.ofReal p) volume +
      (∑ j, ‖Rlp hp j f‖ₑ) ≤ ENNReal.ofReal (C p) * ‖f‖ₑ :=
  Strong.aggregate _ _ (Tlp_norm hp) (Rlp_norm hp) f

theorem Tlp_bound (f : LP p) :
    eLpNorm (pack (fun i j => Tlp hp i j f)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C p) * ‖f‖ₑ := le_self_add.trans (strong_p hp f)

omit [Fact (1 ≤ ENNReal.ofReal p)] in
include hp in
theorem euclidean_W2p {u : X → ℂ} (hf : ContDiff ℝ ∞ u) (hk : HasCompactSupport u) :
    eLpNorm (hessian u) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C p) * eLpNorm (laplacian u) (ENNReal.ofReal p) volume := by
  letI := fact_one hp
  have hm : MemLp (laplacian u) (ENNReal.ofReal p) volume :=
    (laplacian_smooth hf).continuous.memLp_of_hasCompactSupport (laplacian_support hk)
  rw [← eLpNorm_congr_ae (Strong.transfer (Tlp hp) (Tlp_ae hp) hf hk _ hm.coeFn_toLp),
    ← Lp.enorm_toLp hm]
  exact Tlp_bound hp _

end Curvature.Elliptic.CZ
