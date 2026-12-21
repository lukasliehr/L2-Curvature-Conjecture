import Curvature.Sharp.Resolution.Finite
import Curvature.Sharp.PlaneAction.Adjoint

/-!
# Real-valued Fourier blocks

Use the fixed real subspace at every input order. The physical
output is in the original real target. Embedding it is exactly
the corresponding complex block, preserving its full norm.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

open Sobolev (Complexified embedL2)

variable (C : Cutoff) {s : ℝ}

theorem p_symmetric (j : ℕ) : SymmetricSymbol (fun ξ => (p C j ξ : ℂ)) :=
  .of_forall fun _ => by simp

theorem wide_symmetric (N j : ℕ) : SymmetricSymbol (fun ξ => (wide C N j ξ : ℂ)) :=
  .of_forall fun _ => by simp

theorem low_symmetric (J : ℕ) : SymmetricSymbol (fun ξ => (low C J ξ : ℂ)) :=
  .of_forall fun _ => by simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def realBlock (j : ℕ) : Hs.realSpace s 2 E →L[ℝ] L2Class 2 E :=
  (p_symbol C s j).realApply (p_symmetric C j) E
def realEnlarged (N j : ℕ) : Hs.realSpace s 2 E →L[ℝ] L2Class 2 E :=
  (wide_symbol C s N j).realApply (wide_symmetric C N j) E
def realPartialSum (J : ℕ) : Hs.realSpace s 2 E →L[ℝ] L2Class 2 E :=
  (low_symbol C s J).realApply (low_symmetric C J) E

def realProject (j : ℕ) : L2Class 2 E →L[ℝ] L2Class 2 E :=
  (p_symbol C 0 j).realOperator (p_symmetric C j) E
def realWiden (N j : ℕ) : L2Class 2 E →L[ℝ] L2Class 2 E :=
  (wide_symbol C 0 N j).realOperator (wide_symmetric C N j) E
def realProjectLow (J : ℕ) : L2Class 2 E →L[ℝ] L2Class 2 E :=
  (low_symbol C 0 J).realOperator (low_symmetric C J) E

theorem embed_realBlock (j : ℕ) (f : Hs.realSpace s 2 E) :
    embedL2 (realBlock C j f) = block C j f.val :=
  (p_symbol C s j).embed_realApply (p_symmetric C j) f

theorem embed_realEnlarged (N j : ℕ) (f : Hs.realSpace s 2 E) :
    embedL2 (realEnlarged C N j f) = enlarged C N j f.val :=
  (wide_symbol C s N j).embed_realApply (wide_symmetric C N j) f

theorem embed_realPartialSum (J : ℕ) (f : Hs.realSpace s 2 E) :
    embedL2 (realPartialSum C J f) = partialSum C J f.val :=
  (low_symbol C s J).embed_realApply (low_symmetric C J) f

theorem embed_realProject (j : ℕ) (u : L2Class 2 E) :
    embedL2 (realProject C j u) = project C j (embedL2 u) :=
  (p_symbol C 0 j).embed_realOperator (p_symmetric C j) u

theorem embed_realWiden (N j : ℕ) (u : L2Class 2 E) :
    embedL2 (realWiden C N j u) = widen C N j (embedL2 u) :=
  (wide_symbol C 0 N j).embed_realOperator (wide_symmetric C N j) u

theorem embed_realProjectLow (J : ℕ) (u : L2Class 2 E) :
    embedL2 (realProjectLow C J u) = projectLow C J (embedL2 u) :=
  (low_symbol C 0 J).embed_realOperator (low_symmetric C J) u

theorem enorm_realBlock (j : ℕ) (f : Hs.realSpace s 2 E) :
    ‖realBlock C j f‖ₑ = ‖block C j f.val‖ₑ := by
  rw [← embed_realBlock,← ofReal_norm,← ofReal_norm,Sobolev.norm_embedL2]

theorem enorm_realEnlarged (N j : ℕ) (f : Hs.realSpace s 2 E) :
    ‖realEnlarged C N j f‖ₑ = ‖enlarged C N j f.val‖ₑ := by
  rw [← embed_realEnlarged,← ofReal_norm,← ofReal_norm,Sobolev.norm_embedL2]

theorem realPartialSum_eq (J : ℕ) (f : Hs.realSpace s 2 E) :
    realPartialSum C J f = ∑ j ∈ Finset.range (J+1), realBlock C j f := by
  apply Sobolev.embedL2_injective
  simp only [map_sum,embed_realPartialSum,embed_realBlock,partialSum_eq]

theorem realProjectLow_eq (J : ℕ) (u : L2Class 2 E) :
    realProjectLow C J u = ∑ j ∈ Finset.range (J+1), realProject C j u := by
  apply Sobolev.embedL2_injective
  simp only [map_sum,embed_realProjectLow,embed_realProject,projectLow_eq]

def RealLocalized (N j : ℕ) (u : L2Class 2 E) := Localized N j (embedL2 u)

theorem realBlock_localized (j : ℕ) (f : Hs.realSpace s 2 E) :
    RealLocalized 1 j (realBlock C j f) := by
  rw [RealLocalized,embed_realBlock]
  exact block_localized C j f.val

theorem realProject_localized (j : ℕ) (u : L2Class 2 E) :
    RealLocalized 1 j (realProject C j u) := by
  rw [RealLocalized,embed_realProject]
  exact project_localized C j _

end Curvature.Sharp
