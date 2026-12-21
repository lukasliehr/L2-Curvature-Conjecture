import Curvature.Sharp.Resolution.Real
import Curvature.Sharp.Resolution.Slab
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Bochner block maps and extended sequence norms

Definition 23.6(4),(5). Individual spatial blocks and their time
norms use the Hilbert space of the entire array. Only then is the
extended sequence norm taken. This keeps both infinity exponents
and all real smoothness orders available.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

abbrev D (T : ℝ) (E : Type*) [NormedAddCommGroup E] := Lp (H (-2) E) 1 (time T)

variable (C : Cutoff) {T r : ℝ} {E : Type*} [NormedAddCommGroup E]

section Complex
variable [InnerProductSpace ℂ E] [CompleteSpace E]

def slabBlock (j : ℕ) (T : ℝ) : D T E →L[ℂ] Lp (L2Class 2 E) 1 (time T) :=
  (block C j).compLpL 1 (time T)

theorem slabBlock_ae (j : ℕ) (h : D T E) :
    ⇑(slabBlock C j T h) =ᵐ[time T] fun t => block C j (h t) :=
  (block (s := -2) (E := E) C j).coeFn_compLpL (p := 1) (μ := time T) h

theorem block_stronglyMeasurable (j : ℕ) (h : D T E) :
    StronglyMeasurable (fun t => block C j (h t)) :=
  (block C j).continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable h)

theorem block_integrable (j : ℕ) (h : D T E) :
    Integrable (fun t => block C j (h t)) (time T) :=
  (block C j).integrable_comp (memLp_one_iff_integrable.mp (Lp.memLp h))

theorem block_ae_all (h : D T E) {v : ℝ → H (-2) E} (hv : ⇑h =ᵐ[time T] v) :
    ∀ᵐ t ∂time T, ∀ j, slabBlock C j T h t = block C j (v t) := by
  filter_upwards [ae_all_iff.mpr fun j => slabBlock_ae C j h,hv] with t he ht j
  rw [he j,ht]

def blockSize (q : ℝ≥0∞) (h : D T E) (j : ℕ) : ℝ≥0∞ :=
  eLpNorm (fun t => block C j (h t)) q (time T)

theorem blockSize_eq (q : ℝ≥0∞) (h : D T E) (j : ℕ) :
    blockSize C q h j = eLpNorm (slabBlock C j T h) q (time T) :=
  eLpNorm_congr_ae (slabBlock_ae C j h).symm

def besov (q : ℝ≥0∞) (s : ℝ) (a : ℝ≥0∞) (h : D T E) :=
  eLpNorm (fun j => ENNReal.ofReal (scale j ^ s) * blockSize C q h j) a Measure.count

def P (h : D T E) := besov C 2 0 1 h
def B (h : D T E) := besov C ⊤ 0 1 h
def spatialBesov (f : H r E) := ∑' j, ‖block C j f‖ₑ

theorem besov_one (q : ℝ≥0∞) (s : ℝ) (h : D T E) :
    besov C q s 1 h = ∑' j, ENNReal.ofReal (scale j ^ s) * blockSize C q h j := by
  rw [besov,eLpNorm_one_eq_lintegral_enorm,lintegral_count]
  simp only [enorm_eq_self]

theorem besov_top (q : ℝ≥0∞) (s : ℝ) (h : D T E) :
    besov C q s ⊤ h = ⨆ j, ENNReal.ofReal (scale j ^ s) * blockSize C q h j := by
  rw [besov,eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm,essSup_count]
  simp only [enorm_eq_self]

theorem besov_zero_one (q : ℝ≥0∞) (h : D T E) :
    besov C q 0 1 h = ∑' j, blockSize C q h j := by simp [besov_one]

theorem P_eq (h : D T E) : P C h = ∑' j, blockSize C 2 h j := besov_zero_one C 2 h
theorem B_eq (h : D T E) : B C h = ∑' j, blockSize C ⊤ h j := besov_zero_one C ⊤ h

theorem spatialBesov_congr {s : ℝ} {f : H s E} {g : H r E}
    (he : f.frequency =ᵐ[volume] g.frequency) : spatialBesov C f = spatialBesov C g :=
  tsum_congr fun j => congrArg (‖·‖ₑ) (block_congr C j he)

end Complex

end Curvature.Sharp
