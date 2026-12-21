import Curvature.Regional.Atoms.Synthesis

/-!
# Contraction of a represented derivative on a compact cut

Lemma `st:fd181-1:regional-atoms`. The real linear map at each
point is specified by its four columns. Each column need only be
bounded and Borel on the cut. In particular no regularity of the
coefficient family in the label or angle is added.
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

theorem measurable_mask {X V : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V] [Zero V]
    {D : Set X} {f : X → V} (hD : MeasurableSet D) (hf : ContinuousOn f D) :
    Measurable (D.indicator f) := by
  apply measurable_of_restrict_of_restrict_compl hD
  · have he : D.restrict (D.indicator f) = D.restrict f :=
      funext fun p => indicator_of_mem p.property _
    rw [he]
    exact hf.restrict.measurable
  · have he : Dᶜ.restrict (D.indicator f) = fun _ => 0 :=
      funext fun p => indicator_of_notMem p.property _
    rw [he]
    exact measurable_const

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
    {D : Set M} (hD : IsCompact D) {F : ℝ≥0∞}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

include hr hD

theorem atoms (B : Fin 4 → M → V) (hm : ∀ i, Measurable (D.indicator (B i)))
    (hb : ∀ i, ∃ K : ℝ, ∀ p ∈ D, ‖B i p‖ ≤ K)
    (hf : ∀ γ w v, eLpNorm (fun z : P.faceSet γ w v =>
        ∑ i, g z.val (P.L γ w z.val) (C.e i z.val) • B i z.val) 2
      ((P.faceMeasure γ w v).restrict (Subtype.val ⁻¹' D)) ≤ F) :
    eLpNorm (fun p => ∑ i, Connection.D I (C.e i) φ p • B i p) 2
      ((h.spacetime e).restrict D) ≤
      ENNReal.ofReal (2*√2*π) * ENNReal.ofReal (√C₀) * c.budget * F := by
  obtain ⟨Q⟩ := Cartan.Plancherel.joint_exists c
  have hh (i) : MemLp (B i) ⊤ ((h.spacetime e).restrict D) := by
    obtain ⟨K,hK⟩ := hb i
    refine memLp_top_of_bound ((hm i).aestronglyMeasurable.congr ?_) K
      ((ae_restrict_mem hD.measurableSet).mono hK)
    exact (ae_restrict_mem hD.measurableSet).mono fun _ hp => indicator_of_mem hp _
  rw [← eLpNorm_congr_ae (packet_integral e hr hD Q hh),← Lp.enorm_def]
  exact (enorm_integral_le_lintegral_enorm _).trans (packet_bound e hD Q hh P hm hf)

theorem atoms_continuous (B : Fin 4 → M → V) (hb : ∀ i, ContinuousOn (B i) D)
    (hf : ∀ γ w v, eLpNorm (fun z : P.faceSet γ w v =>
        ∑ i, g z.val (P.L γ w z.val) (C.e i z.val) • B i z.val) 2
      ((P.faceMeasure γ w v).restrict (Subtype.val ⁻¹' D)) ≤ F) :
    eLpNorm (fun p => ∑ i, Connection.D I (C.e i) φ p • B i p) 2
      ((h.spacetime e).restrict D) ≤
      ENNReal.ofReal (2*√2*π) * ENNReal.ofReal (√C₀) * c.budget * F :=
  atoms e hr hD B (fun i => measurable_mask hD.measurableSet (hb i))
    (fun i => hD.exists_bound_of_continuousOn (hb i)) hf

theorem atoms_scalar (B : Fin 4 → M → ℝ) (hm : ∀ i, Measurable (D.indicator (B i)))
    (hb : ∀ i, ∃ K : ℝ, ∀ p ∈ D, ‖B i p‖ ≤ K)
    (hf : ∀ γ w v, eLpNorm (fun z : P.faceSet γ w v =>
        ∑ i, g z.val (P.L γ w z.val) (C.e i z.val) * B i z.val) 2
      ((P.faceMeasure γ w v).restrict (Subtype.val ⁻¹' D)) ≤ F) :
    eLpNorm (fun p => ∑ i, Connection.D I (C.e i) φ p * B i p) 2
      ((h.spacetime e).restrict D) ≤
      ENNReal.ofReal (2*√2*π) * ENNReal.ofReal (√C₀) * c.budget * F :=
  atoms e hr hD B hm hb hf

end Curvature.Regional
