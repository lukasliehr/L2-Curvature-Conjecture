import Curvature.Sharp.Resolution.Norms
import Curvature.Sharp.Resolution.Slices
import Curvature.Sharp.Setting.Overlap

/-!
# The two slab inclusions

Both classes take values in the same H⁻². The formulas use the
actual slice representatives, and give identical Bochner classes
on the overlap. No finiteness of any other mixed norm is assumed.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

open TopologicalSpace
open Fourier.ProductL2 (slice)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [SeparableSpace E]
    {T : ℝ} {q : ℝ≥0∞} {u : ℝ × X → E}

def fromL1 (hu : Integrable u (slab T)) : D T E :=
  (l1 E).compLpL 1 (time T) ((sliceOne_integrable hu).1.toLp _)

theorem fromL1_ae (hu : Integrable u (slab T)) :
    ⇑(fromL1 hu) =ᵐ[time T] fun t => l1 E (sliceOne u t) := by
  let h := (sliceOne_integrable hu).1
  exact ((l1 E).coeFn_compLpL (h.toLp _)).trans (h.coeFn_toLp.fun_comp (l1 E))

theorem fromL1_bound (hu : Integrable u (slab T)) :
    ‖fromL1 hu‖ₑ ≤ ENNReal.ofReal ((4*π)^(-(1/2:ℝ))) * eLpNorm u 1 (slab T) := by
  rw [Lp.enorm_def,eLpNorm_congr_ae (fromL1_ae hu),← (sliceOne_integrable hu).2.1]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun _ => l1_norm _) 1

variable [CompleteSpace E]

def fromL2 (hq : 1 ≤ q) (hu : AEStronglyMeasurable u (slab T)) (hf : tx T q 2 u < ⊤) :
    D T E :=
  (l2 E).compLpL 1 (time T) ((sliceTwo_integrable hq hu hf).1.toLp _)

theorem fromL2_ae (hq : 1 ≤ q) (hu : AEStronglyMeasurable u (slab T)) (hf : tx T q 2 u < ⊤) :
    ⇑(fromL2 hq hu hf) =ᵐ[time T] fun t => l2 E (slice volume u t) := by
  let h := (sliceTwo_integrable hq hu hf).1
  exact ((l2 E).coeFn_compLpL (h.toLp _)).trans (h.coeFn_toLp.fun_comp (l2 E))

theorem fromL2_bound (hq : 1 ≤ q) (hu : AEStronglyMeasurable u (slab T))
    (hf : tx T q 2 u < ⊤) :
    ‖fromL2 hq hu hf‖ₑ ≤ ENNReal.ofReal T ^ (1-1/q.toReal) * tx T q 2 u := by
  rw [Lp.enorm_def,eLpNorm_congr_ae (fromL2_ae hq hu hf)]
  exact (eLpNorm_mono fun _ => l2_norm _).trans (sliceTwo_integrable hq hu hf).2.1

theorem fromL1_eq_fromL2 (hu : Integrable u (slab T)) (hq : 1 ≤ q)
    (hf : tx T q 2 u < ⊤) :
    fromL1 hu = fromL2 hq hu.aestronglyMeasurable hf := by
  apply Lp.ext
  refine (fromL1_ae hu).trans (EventuallyEq.trans ?_ (fromL2_ae hq hu.aestronglyMeasurable hf).symm)
  filter_upwards [(sliceOne_integrable hu).2.2,(sliceTwo_integrable hq hu.1 hf).2.2]
    with t ht ht' using l1_eq_l2 (ht.trans ht'.symm)

omit [SeparableSpace E] in
theorem block_l2 (C : Cutoff) (j : ℕ) (u : L2Class 2 E) :
    block C j (l2 E u) = project C j u := by
  apply (Lp.fourierTransformₗᵢ X E).injective
  apply Lp.ext
  refine (block_fourier C j _).trans (EventuallyEq.trans ?_ (project_fourier C j u).symm)
  exact (frequency_l2 u).mono fun _ he => congrArg (_ • ·) he

theorem block_fromL2 (C : Cutoff) (j : ℕ) (hq : 1 ≤ q)
    (hu : AEStronglyMeasurable u (slab T)) (hf : tx T q 2 u < ⊤) :
    (fun t => block C j (fromL2 hq hu hf t)) =ᵐ[time T] fun t => project C j (slice volume u t) := by
  filter_upwards [fromL2_ae hq hu hf] with t ht
  rw [ht,block_l2]

end Curvature.Sharp
