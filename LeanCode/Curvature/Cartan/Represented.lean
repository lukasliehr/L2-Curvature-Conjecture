import Curvature.Cartan.Represented.Integral
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Phase families and represented scalar fields

Part 18, Definition 122.11 (`st:cartan-wave:represented`). The
coefficients are weighted L² classes. The budget belongs to the
supplied representation. The identity on every compact region cuts
the derivative, leaving the time mask outside differentiation.
-/

open Filter MeasureTheory Set Module TopologicalSpace IsManifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Cartan
open Angular (Sphere σ)
open Harmonic (X)
open Temporal (Leaf)
open Connection (Setting)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)
local notation "b₃" => (EuclideanSpace.basisFun (Fin 3) ℝ)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} {C : Setting I g t} {J : Time.Domain} {a : J} {b : ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Φ : ℝ × Leaf J t a → M} {Γ : Type*} [MeasurableSpace Γ] [MeasurableSpace M]
    {h : ReferenceSlab C J a b Φ} {C₀ : ℝ} {ν : Measure Γ} (P : PhaseFamily h C₀ ν)
    [MeasurableSpace E] [BorelSpace E] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι ℝ E)

namespace PhaseFamily

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology M] [T2Space M] in
theorem moving_cuts :
    MeasurableSet {z : Γ × M | t z.2 ∈ P.cut z.1} ∧
    MeasurableSet {z : Γ × M | t z.2 ∈ interior (P.cut z.1)} := by
  have ht : Measurable (fun z : Γ × M => t z.2) :=
    h.product.clock_smooth.continuous.measurable.comp measurable_snd
  have hb : Measurable (fun z : Γ × M => (P.birth z.1).val) :=
    measurable_subtype_coe.comp (P.measurable_birth.comp measurable_fst)
  have he := (P.measurable_sign.comp (measurable_fst (β := M))).mul (ht.sub hb)
  refine ⟨(P.ord.measurableSet.preimage ht).inter
    (measurableSet_le measurable_const he),?_⟩
  simp_rw [P.cut_interior]
  exact (isOpen_interior.measurableSet.preimage ht).inter (measurableSet_lt measurable_const he)

variable (c : Coefficients ν) (Q : Plancherel.Joint c)
    {D : Set M} (i : Fin 4)

/-- The real part operates on a Hilbert class, after the Bochner integral. -/
def synthesis (D : Set M) (i : Fin 4) : Lp ℝ 2 ((h.spacetime e).restrict D) :=
  Complex.reCLM.compLpL 2 _ (∫ γ, ∫ w, P.classes e i Q D (γ,w) ∂σ ∂ν)

theorem synthesis_eq (hD : IsCompact D) :
    let T := Complex.reCLM.compLpL 2 ((h.spacetime e).restrict D)
    ‖T‖ ≤ 1 ∧ Integrable (fun z => T (P.classes e i Q D z)) (ν.prod σ) ∧
    P.synthesis e c Q D i = ∫ z, T (P.classes e i Q D z) ∂ν.prod σ := by
  intro T
  have hi := P.integrable e i Q hD
  refine ⟨(Complex.reCLM.norm_compLpL_le).trans_eq Complex.reCLM_norm,
    T.integrable_comp hi, ?_⟩
  rw [synthesis, (P.iterated e i Q hD).2.2, T.integral_comp_comm hi]

theorem synthesis_congr (Q' : Plancherel.Joint c) (hD : IsCompact D) :
    P.synthesis e c Q D i = P.synthesis e c Q' D i := by
  rw [synthesis,synthesis,P.integral_congr e i Q hD Q']

omit [T2Space M] in
theorem exceptional_inner (γ : Γ)
    (hi : ¬ Integrable (fun w => P.classes e i Q D (γ,w)) σ) :
    (∫ w, P.classes e i Q D (γ,w) ∂σ) = 0 := integral_undef hi

/-- The mask is on the derivative of the scalar, including at the
attained ends. -/
def masked (C : Setting I g t) (Istar : Set ℝ) (φ : M → ℝ) (i : Fin 4) :=
  (t ⁻¹' Istar).indicator (Connection.D I (C.e i) φ)

include h in
theorem masked_mem {Istar : Set ℝ} (hs : Istar.OrdConnected) {φ : M → ℝ}
    (hφ : SmoothScalar I φ) (hD : IsCompact D) :
    MemLp (masked C Istar φ i) 2 ((h.spacetime e).restrict D) := by
  letI : IsFiniteMeasure ((h.spacetime e).restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (h.finite_compact e D hD).1⟩
  have hc : Continuous (Connection.D I (C.e i) φ) :=
    (hφ.directional (C.smooth i)).mdifferentiable.continuous
  obtain ⟨K,hK⟩ := hD.exists_bound_of_continuousOn hc.continuousOn
  exact (MemLp.of_bound hc.aestronglyMeasurable K
    ((ae_restrict_mem hD.measurableSet).mono hK)).indicator
      (hs.measurableSet.preimage h.product.clock_smooth.continuous.measurable)

/-- A representation with the specified phase family and coefficient
classes. A single joint representative suffices by `synthesis_congr`. -/
structure Represents (Istar : Set ℝ) (φ : M → ℝ) : Prop where
  smooth : SmoothScalar I φ
  interval : Istar.OrdConnected
  contains : P.interval ⊆ Istar
  subset : Istar ⊆ J.carrier
  identity : ∀ Q : Plancherel.Joint c, ∀ D, IsCompact D → ∀ i,
    ⇑(P.synthesis e c Q D i) =ᵐ[(h.spacetime e).restrict D] masked C Istar φ i

theorem represents_of_joint {Istar : Set ℝ} {φ : M → ℝ}
    (hf : SmoothScalar I φ) (hi : Istar.OrdConnected)
    (hp : P.interval ⊆ Istar) (hs : Istar ⊆ J.carrier)
    (he : ∀ D, IsCompact D → ∀ i,
      ⇑(P.synthesis e c Q D i) =ᵐ[(h.spacetime e).restrict D] masked C Istar φ i) :
    P.Represents e c Istar φ := by
  refine ⟨hf,hi,hp,hs,fun Q' D hD i => ?_⟩
  rw [← P.synthesis_congr e c Q i Q' hD]
  exact he D hD i

theorem Represents.class_identity {Istar : Set ℝ} {φ : M → ℝ}
    (hr : P.Represents e c Istar φ) (hD : IsCompact D) :
    (masked_mem (h := h) e i hr.interval hr.smooth hD).toLp _ =
      P.synthesis e c Q D i :=
  Lp.ext (((masked_mem (h := h) e i hr.interval hr.smooth hD).coeFn_toLp).trans
    (hr.identity Q D hD i).symm)

end PhaseFamily
end Curvature.Cartan
