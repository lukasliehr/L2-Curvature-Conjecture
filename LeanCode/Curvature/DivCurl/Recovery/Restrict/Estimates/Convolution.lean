import Curvature.DivCurl.Recovery.Control

/-!
# Completed norms of the finite convolutions

For `st:a21-intrinsic-recovery:bounds`, separate the number of ordered
pairs of derivative counts from the bound on each product. The fourth
norm product estimate also works at the initial induction step.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold
noncomputable section

namespace Curvature.DivCurl

namespace Recovery.Commute

variable {A : Type*} [MeasurableSpace A] {μ : Measure A}

theorem four_mul_four {f g : A → ℝ} (hf : Measurable f) (hg : Measurable g) :
    eLpNorm (f * g) 2 μ ≤ eLpNorm f 4 μ * eLpNorm g 4 μ := by
  haveI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  have h := eLpNorm_smul_le_mul_eLpNorm (μ := μ) (p := 4) (q := 4) (r := 2)
    hg.aestronglyMeasurable hf.aestronglyMeasurable
  exact h

theorem convolution_measurable (f g : ℕ → A → ℝ)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i)) (t : ℕ) :
    Measurable (fun x => convolution (fun i => f i x) (fun j => g j x) t) :=
  Finset.measurable_fun_sum _ fun i _ => (hf i).mul (hg (t-i))

theorem convolution_lp {p : ℝ≥0∞} (hp : 1 ≤ p) (f g : ℕ → A → ℝ)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i)) (t : ℕ)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ≤ t, eLpNorm (f i * g (t-i)) p μ ≤ ENNReal.ofReal C) :
    eLpNorm (fun x => convolution (fun i => f i x) (fun j => g j x) t) p μ ≤
      ENNReal.ofReal (((t+1 : ℕ) : ℝ) * C) := by
  refine (Sequence.extended_triangle μ hp (Finset.range (t+1))
    (fun i => f i * g (t-i)) (fun i _ => (hf i).mul (hg (t-i)))).trans ?_
  refine (Finset.sum_le_sum (fun i hi => h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))).trans_eq ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hC),Finset.sum_const,
    Finset.card_range,nsmul_eq_mul]

end Recovery.Commute

namespace MaximalVacuum

open Harmonic (X)
open Recovery.Commute

local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "I" => 𝓘(ℝ,X)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    [ChartedSpace X M] [ChartedSpace K Y] [FiniteDimensional ℝ F]
    [IsManifold I ∞ M] [IsManifold J ∞ Y]
    {g : BilinearField J Y} {j : M → Y} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := X) g j T o)
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

theorem measurable_kJetLength (i : ℕ) :
    Measurable (α := h.spatial.spatialSpace b₀) (h.kJetLength i) :=
  h.spatial.spatialVolume_measurable b₀
    (h.spatial.continuous_tensorNorm_regular
      (h.spatial.covJets_regular (h.k_smooth Initial.basis).coarea i)).measurable

theorem measurable_uJet (a t : ℕ) :
    Measurable (α := h.spatial.spatialSpace b₀) (h.uJet a t) :=
  h.spatial.spatialVolume_measurable b₀ (h.uJet_continuous a t).measurable

theorem measurable_uError (a t : ℕ) :
    Measurable (α := h.spatial.spatialSpace b₀) (h.uError a t) :=
  convolution_measurable (A := h.spatial.spatialSpace b₀) h.kJetLength (h.uJet a)
    h.measurable_kJetLength (h.measurable_uJet a) t

end MaximalVacuum

end Curvature.DivCurl
