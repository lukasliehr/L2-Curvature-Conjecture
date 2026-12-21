import Curvature.Regional.Atoms.Coarea

/-!
# Contracting the differentiated identity before taking a norm

Lemma `st:fd181-1:regional-atoms`. Use the real-part identity in
the compactly restricted L² space for all four components. Bring
the four real multipliers and the sum inside the Bochner integral.
Only then estimate the norm through the common coarea bound.
-/

open Filter MeasureTheory Set Module IsManifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Regional
open Cartan (ReferenceSlab PhaseFamily Coefficients)
open Angular (Sphere σ)
open Harmonic (X)
open Temporal (Leaf)
open Connection (Setting)

local notation "S" => 𝓘(ℝ,X)

open Cartan.Plancherel (Joint)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} {C : Setting I g t} {J : Time.Domain} {a : J} {b : ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Φ : ℝ × Leaf J t a → M} {Γ : Type*} [MeasurableSpace Γ] [MeasurableSpace M]
    {h : ReferenceSlab C J a b Φ} {C₀ : ℝ} {ν : Measure Γ} {P : PhaseFamily h C₀ ν}
    [MeasurableSpace E] [BorelSpace E] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι ℝ E)
    {c : Coefficients ν} {φ : M → ℝ} (hr : P.Represents e c J.carrier φ)
    {D : Set M} (hD : IsCompact D) (Q : Joint c)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {B : Fin 4 → M → V}
    (hb : ∀ i, MemLp (B i) ⊤ ((h.spacetime e).restrict D))

def packet (P : PhaseFamily h C₀ ν) (z : Γ × Sphere) :
    Lp V 2 ((h.spacetime e).restrict D) :=
  ∑ i, column (hb i) (Complex.reCLM.compLpL 2 _ (P.classes e i Q D z))

include hr hD in
theorem packet_integral :
    ⇑(∫ z, packet e Q hb P z ∂ν.prod σ) =ᵐ[(h.spacetime e).restrict D]
      fun p => ∑ i, Connection.D I (C.e i) φ p • B i p := by
  let μ := (h.spacetime e).restrict D
  let f (i) (z) := Complex.reCLM.compLpL 2 μ (P.classes e i Q D z)
  have hi (i) : Integrable (f i) (ν.prod σ) := (P.synthesis_eq e c Q i hD).2.1
  have he (i) : ⇑(∫ z, f i z ∂ν.prod σ) =ᵐ[μ] Connection.D I (C.e i) φ := by
    have hh : P.synthesis e c Q D i = ∫ z, f i z ∂ν.prod σ :=
      (P.synthesis_eq e c Q i hD).2.2
    rw [← hh]
    exact (hr.identity Q D hD i).trans (.of_forall fun p =>
      indicator_of_mem (show p ∈ t ⁻¹' J.carrier from h.product.values p) _)
  have hsum : (∫ z, packet e Q hb P z ∂ν.prod σ) =
      ∑ i, column (hb i) (∫ z, f i z ∂ν.prod σ) := by
    change (∫ z, ∑ i, column (hb i) (f i z) ∂ν.prod σ) = _
    rw [integral_finsetSum _ (fun i _ => (column (hb i)).integrable_comp (hi i))]
    exact Finset.sum_congr rfl fun i _ => (column (hb i)).integral_comp_comm (hi i)
  rw [hsum]
  exact columns_ae hb _ he

include hD in
omit [CompleteSpace V] in
theorem packet_ae (P : PhaseFamily h C₀ ν) :
    ∀ᵐ z ∂ν.prod σ, ⇑(packet e Q hb P z) =ᵐ[(h.spacetime e).restrict D]
      contracted P B z.1 z.2 (Q.fibre z) := by
  filter_upwards [ae_all_iff.mpr (fun i => P.ae_field e i Q hD)] with z hz
  refine columns_ae hb (fun i => Complex.reCLM.compLpL 2 _ (P.classes e i Q D z))
    (f := fun i p => (P.field i Q z p).re) ?_
  intro i
  exact (Complex.reCLM.coeFn_compLpL _).trans ((hz i).2.fun_comp Complex.reCLM)

variable [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

include hD in
omit [CompleteSpace V] in
theorem packet_bound (P : PhaseFamily h C₀ ν) (hm : ∀ i, Measurable (D.indicator (B i)))
    {F : ℝ≥0∞} (hF : ∀ γ w v, faceTest P B γ w D v ≤ F) :
    (∫⁻ z, ‖packet e Q hb P z‖ₑ ∂ν.prod σ) ≤
      ENNReal.ofReal (2*√2*π) * ENNReal.ofReal (√C₀) * c.budget * F := by
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (√C₀) * Q.size z * F ∂ν.prod σ := by
      refine lintegral_mono_ae ?_
      filter_upwards [packet_ae e hD Q hb P] with z hz
      rw [Lp.enorm_def,eLpNorm_congr_ae hz]
      exact contracted_bound P B z.1 z.2 (Q.fibre z) e hD.measurableSet hm
        (Q.measurable_fibre z) (hF z.1 z.2)
    _ ≤ _ := by
      have hq : Measurable (fun z => ENNReal.ofReal (√C₀) * Q.size z) :=
        measurable_const.mul Q.measurable_size
      rw [lintegral_mul_const _ hq,
        lintegral_const_mul _ Q.measurable_size]
      exact (mul_le_mul_left (mul_le_mul_right Q.integral_size _) _).trans_eq (by ring)

end Curvature.Regional
