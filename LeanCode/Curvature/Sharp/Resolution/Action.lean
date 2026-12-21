import Curvature.Sharp.Resolution.Support
import Curvature.Sharp.PlaneAction.Symbol

/-!
# Action of the resolution on any Sobolev order

Definition 23.6(2),(3). Each output is a physical L² class.
The formula for its Fourier transform uses the unweighted
frequency representative, so it is independent of the order
chosen to represent the input.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

theorem compact_symbol {b : X → ℝ} (s : ℝ) (hc : Continuous b) (hk : HasCompactSupport b) :
    Symbol s (fun ξ => (b ξ : ℂ)) := by
  have hh := Complex.continuous_ofReal.comp hc
  have hs : HasCompactSupport (Complex.ofReal ∘ b) := hk.comp_left Complex.ofReal_zero
  have hw := (Sobolev.weight_pow_growth (-s) (V := X)).1.continuous
  exact ⟨hh.measurable,((hw.smul hh).memLp_top_of_hasCompactSupport hs.smul_left volume).2⟩

variable (C : Cutoff) {s r : ℝ}

theorem p_symbol (s : ℝ) (j : ℕ) : Symbol s (fun ξ => (p C j ξ : ℂ)) :=
  compact_symbol s (p_smooth C j).continuous (p_compact C j)

theorem low_symbol (s : ℝ) (J : ℕ) : Symbol s (fun ξ => (low C J ξ : ℂ)) :=
  compact_symbol s (low_smooth C J).continuous (low_compact C J)

theorem wide_symbol (s : ℝ) (N j : ℕ) : Symbol s (fun ξ => (wide C N j ξ : ℂ)) :=
  compact_symbol s (wide_smooth C N j).continuous (wide_compact C N j)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def block (j : ℕ) : H s E →L[ℂ] L2Class 2 E := (p_symbol C s j).apply E
def enlarged (N j : ℕ) : H s E →L[ℂ] L2Class 2 E := (wide_symbol C s N j).apply E
def partialSum (J : ℕ) : H s E →L[ℂ] L2Class 2 E := (low_symbol C s J).apply E

def project (j : ℕ) : L2Class 2 E →L[ℂ] L2Class 2 E := (p_symbol C 0 j).operator E
def widen (N j : ℕ) : L2Class 2 E →L[ℂ] L2Class 2 E := (wide_symbol C 0 N j).operator E
def projectLow (J : ℕ) : L2Class 2 E →L[ℂ] L2Class 2 E := (low_symbol C 0 J).operator E

theorem block_fourier (j : ℕ) (f : H s E) :
    (𝓕 (block C j f) : L2Class 2 E) =ᵐ[volume] fun ξ => p C j ξ • f.frequency ξ := by
  simpa only [Complex.coe_smul] using! (p_symbol C s j).fourier f

theorem enlarged_fourier (N j : ℕ) (f : H s E) :
    (𝓕 (enlarged C N j f) : L2Class 2 E) =ᵐ[volume] fun ξ => wide C N j ξ • f.frequency ξ := by
  simpa only [Complex.coe_smul] using! (wide_symbol C s N j).fourier f

theorem partialSum_fourier (J : ℕ) (f : H s E) :
    (𝓕 (partialSum C J f) : L2Class 2 E) =ᵐ[volume] fun ξ => low C J ξ • f.frequency ξ := by
  simpa only [Complex.coe_smul] using! (low_symbol C s J).fourier f

theorem project_fourier (j : ℕ) (u : L2Class 2 E) :
    (𝓕 (project C j u) : L2Class 2 E) =ᵐ[volume]
      fun ξ => p C j ξ • (𝓕 u : L2Class 2 E) ξ := by
  simpa only [Complex.coe_smul] using! (p_symbol C 0 j).operator_fourier u

theorem widen_fourier (N j : ℕ) (u : L2Class 2 E) :
    (𝓕 (widen C N j u) : L2Class 2 E) =ᵐ[volume]
      fun ξ => wide C N j ξ • (𝓕 u : L2Class 2 E) ξ := by
  simpa only [Complex.coe_smul] using! (wide_symbol C 0 N j).operator_fourier u

theorem projectLow_fourier (J : ℕ) (u : L2Class 2 E) :
    (𝓕 (projectLow C J u) : L2Class 2 E) =ᵐ[volume]
      fun ξ => low C J ξ • (𝓕 u : L2Class 2 E) ξ := by
  simpa only [Complex.coe_smul] using! (low_symbol C 0 J).operator_fourier u

theorem block_norm (j : ℕ) (f : H s E) :
    ‖block C j f‖ₑ = eLpNorm (fun ξ => p C j ξ • f.frequency ξ) 2 volume := by
  simpa only [Complex.coe_smul] using! (p_symbol C s j).norm_eq f

theorem enlarged_norm (N j : ℕ) (f : H s E) :
    ‖enlarged C N j f‖ₑ = eLpNorm (fun ξ => wide C N j ξ • f.frequency ξ) 2 volume := by
  simpa only [Complex.coe_smul] using! (wide_symbol C s N j).norm_eq f

theorem block_congr (j : ℕ) {f : H s E} {g : H r E}
    (he : f.frequency =ᵐ[volume] g.frequency) : block C j f = block C j g :=
  (p_symbol C s j).congr (p_symbol C r j) f g (he.mono fun _ h => congrArg (_ • ·) h)

theorem enlarged_congr (N j : ℕ) {f : H s E} {g : H r E}
    (he : f.frequency =ᵐ[volume] g.frequency) : enlarged C N j f = enlarged C N j g :=
  (wide_symbol C s N j).congr (wide_symbol C r N j) f g (he.mono fun _ h => congrArg (_ • ·) h)

theorem partialSum_congr (J : ℕ) {f : H s E} {g : H r E}
    (he : f.frequency =ᵐ[volume] g.frequency) : partialSum C J f = partialSum C J g :=
  (low_symbol C s J).congr (low_symbol C r J) f g (he.mono fun _ h => congrArg (_ • ·) h)

end Curvature.Sharp
