import Curvature.Sharp.Resolution.Data
import Curvature.Sharp.Resolution.RealNorms
import Curvature.Sharp.Setting.Real

/-!
# The plane and slab Fourier resolution

Definition 23.6 (`st:sharp-a:resolution-def`). The real and complex
assignments on either input class use the same common realization.
All size comparisons concern the pointwise Hilbert norm.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

open Fourier.ProductL2 (slice)
open Sobolev (Complexified embedL2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : ℝ} {q : ℝ≥0∞} {u : ℝ × X → E}

def realFromL1 (hu : Integrable u (slab T)) : RealD T E :=
  (realL1 E).compLpL 1 (time T) ((sliceOne_integrable hu).1.toLp _)

theorem realFromL1_ae (hu : Integrable u (slab T)) :
    ⇑(realFromL1 hu) =ᵐ[time T] fun t => realL1 E (sliceOne u t) := by
  let h := (sliceOne_integrable hu).1
  exact ((realL1 E).coeFn_compLpL (h.toLp _)).trans (h.coeFn_toLp.fun_comp (realL1 E))

theorem realFromL1_bound (hu : Integrable u (slab T)) :
    ‖realFromL1 hu‖ₑ ≤ ENNReal.ofReal ((4*π)^(-(1/2:ℝ))) * eLpNorm u 1 (slab T) := by
  rw [Lp.enorm_def,eLpNorm_congr_ae (realFromL1_ae hu),← (sliceOne_integrable hu).2.1]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun _ => realL1_norm _) 1

def realFromL2 (hq : 1 ≤ q) (hu : AEStronglyMeasurable u (slab T)) (hf : tx T q 2 u < ⊤) :
    RealD T E :=
  (realL2 E).compLpL 1 (time T) ((sliceTwo_integrable hq hu hf).1.toLp _)

theorem realFromL2_ae (hq : 1 ≤ q) (hu : AEStronglyMeasurable u (slab T)) (hf : tx T q 2 u < ⊤) :
    ⇑(realFromL2 hq hu hf) =ᵐ[time T] fun t => realL2 E (slice volume u t) := by
  let h := (sliceTwo_integrable hq hu hf).1
  exact ((realL2 E).coeFn_compLpL (h.toLp _)).trans (h.coeFn_toLp.fun_comp (realL2 E))

theorem realFromL2_bound (hq : 1 ≤ q) (hu : AEStronglyMeasurable u (slab T))
    (hf : tx T q 2 u < ⊤) :
    ‖realFromL2 hq hu hf‖ₑ ≤ ENNReal.ofReal T ^ (1-1/q.toReal) * tx T q 2 u := by
  rw [Lp.enorm_def,eLpNorm_congr_ae (realFromL2_ae hq hu hf)]
  exact (eLpNorm_mono fun _ => realL2_norm _).trans (sliceTwo_integrable hq hu hf).2.1

theorem realFromL1_eq_realFromL2 (hu : Integrable u (slab T)) (hq : 1 ≤ q)
    (hf : tx T q 2 u < ⊤) :
    realFromL1 hu = realFromL2 hq hu.aestronglyMeasurable hf := by
  apply Lp.ext
  refine (realFromL1_ae hu).trans
    (EventuallyEq.trans ?_ (realFromL2_ae hq hu.aestronglyMeasurable hf).symm)
  filter_upwards [(sliceOne_integrable hu).2.2,(sliceTwo_integrable hq hu.1 hf).2.2]
    with t ht ht'
  apply Subtype.ext
  exact l1_eq_l2 ((embedL1_ae _).trans
    (((ht.trans ht'.symm).fun_comp Complexified.embed).trans (Sobolev.embedL2_ae _).symm))

theorem realBlock_l2 (C : Cutoff) (j : ℕ) (u : L2Class 2 E) :
    realBlock C j (realL2 E u) = realProject C j u := by
  apply Sobolev.embedL2_injective
  rw [embed_realBlock,embed_realProject]
  exact block_l2 C j (embedL2 u)

end Curvature.Sharp
