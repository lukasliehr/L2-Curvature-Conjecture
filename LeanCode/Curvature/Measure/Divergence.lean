import Curvature.Measure.Divergence.Parts
import Curvature.Analysis.Partition

/-!
# Integration by parts on a manifold

Part 2, Lemma 10.55 (`st:geometry:global-parts`). Use a finite smooth
partition near the intersection of the supports. Localizing the scalar
test leaves the vector field fixed. The resulting derivatives sum to
the derivative of the original test near the compact set, and every
paired integrand is zero elsewhere.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Topology Manifold

noncomputable section

namespace Curvature

open Chart Atlas

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M]
    {g : BilinearField 𝓘(ℝ, E) M} {V : ∀ p : M, TangentSpace 𝓘(ℝ, E) p}
    {φ : M → ℝ} {p : M}
local notation "I" => 𝓘(ℝ, E)

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- Differentiate a finite sum only where it agrees with the given function. -/
theorem action_of_local_sum {n : ℕ} {u : Fin n → M → ℝ}
    (hu : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) 1 (u i))
    (he : (fun z ↦ ∑ i, u i z) =ᶠ[𝓝 p] φ)
    (v : TangentSpace I p) :
    (∑ i, mvfderiv I (u i) p v) = mvfderiv I φ p v := by
  have hd (s : Finset (Fin n)) :
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z ↦ ∑ i ∈ s, u i z) p ∧
      (∑ i ∈ s, mvfderiv I (u i) p v) = mvfderiv I (fun z ↦ ∑ i ∈ s, u i z) p v := by
    induction s using Finset.induction_on with
    | empty => simp [mdifferentiableAt_const, mvfderiv_const]
    | @insert i s hi ih =>
      have h := (hu i p).mdifferentiableAt one_ne_zero
      simp only [Finset.sum_insert hi]
      refine ⟨h.add ih.1, ?_⟩
      rw [ih.2]
      exact (DFunLike.congr_fun (mvfderiv_add h ih.1) v).symm
  rw [(hd Finset.univ).2]
  exact DFunLike.congr_fun (he.mfderiv_eq («I» := I) (I' := 𝓘(ℝ, ℝ))) v

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [T2Space M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)

/-- Both integrands are absolutely integrable for the geometric volume.
The identity holds for any signature, including the zero-dimensional case. -/
theorem SmoothMetric.global_parts (hg : SmoothMetric I g)
    (hV : ContMDiff I (I).tangent 1 (T% V)) (hφ : ContMDiff I 𝓘(ℝ, ℝ) 1 φ)
    (hK : IsCompact (tsupport φ ∩ vectorSupport V)) :
    Integrable (fun p ↦ φ p * hg.divergence V p) (hg.volumeMeasure b) ∧
    Integrable (fun p ↦ mvfderiv I φ p (V p)) (hg.volumeMeasure b) ∧
    (∫ p, φ p * hg.divergence V p ∂hg.volumeMeasure b) =
      -(∫ p, mvfderiv I φ p (V p) ∂hg.volumeMeasure b) := by
  let K := tsupport φ ∩ vectorSupport V
  have hcov : K ⊆ ⋃ x : M, (chartAt E x).source :=
    fun p _ ↦ mem_iUnion.mpr ⟨p, mem_chart_source E p⟩
  obtain ⟨n, idx, ρ, _, _, hρ, _, W, hW, hKW, hone⟩ := finite_smooth_partition I hK
    (fun p ↦ (chartAt E p).source) (fun p ↦ (chartAt E p).open_source) hcov
  let u := fun (i : Fin n) (p : M) ↦ ρ i p * φ p
  have hu (i) : ContMDiff I 𝓘(ℝ, ℝ) 1 (u i) :=
    ((ρ i).contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).mul hφ
  have hsub (i) : tsupport (u i) ⊆ tsupport (ρ i) ∩ tsupport φ := by
    apply closure_minimal _ ((isClosed_tsupport _).inter (isClosed_tsupport _))
    intro p hp
    have h := mul_ne_zero_iff.mp hp
    exact ⟨subset_closure h.1, subset_closure h.2⟩
  have hKi (i) : tsupport (u i) ∩ vectorSupport V ⊆ K :=
    fun _ h ↦ ⟨(hsub i h.1).2, h.2⟩
  have hcompact (i) : IsCompact (tsupport (u i) ∩ vectorSupport V) :=
    hK.of_isClosed_subset ((isClosed_tsupport _).inter isClosed_closure) (hKi i)
  have hc (i) : tsupport (u i) ∩ vectorSupport V ⊆ (chartAt E (idx i)).source :=
    fun _ h ↦ (hρ i).2 (hsub i h.1).1
  let A := fun (ψ : M → ℝ) (p : M) ↦ ψ p * hg.divergence V p
  let B := fun (ψ : M → ℝ) (p : M) ↦ mvfderiv I ψ p (V p)
  have hs (p) : (∑ i, A (u i) p) = A φ p ∧ (∑ i, B (u i) p) = B φ p := by
    by_cases hp : p ∈ K
    · have he : (fun z ↦ ∑ i, u i z) =ᶠ[𝓝 p] φ := by
        filter_upwards [hW.eventually_mem (hKW hp)] with z hz
        simp only [u, ← Finset.sum_mul, hone z hz, one_mul]
      exact ⟨by unfold A; rw [← Finset.sum_mul, show ∑ i, u i p = φ p from he.eq_of_nhds],
        action_of_local_sum hu he (V p)⟩
    · have hz {ψ : M → ℝ} (h : tsupport ψ ∩ vectorSupport V ⊆ K) :
          A ψ p = 0 ∧ B ψ p = 0 :=
        ⟨not_ne_iff.mp fun hn ↦ hp (h (hg.divergence_product_support hV hn)),
          not_ne_iff.mp fun hn ↦ hp (h (vector_action_support hn))⟩
      exact ⟨(Finset.sum_eq_zero fun i _ ↦ (hz (hKi i)).1).trans (hz Subset.rfl).1.symm,
        (Finset.sum_eq_zero fun i _ ↦ (hz (hKi i)).2).trans (hz Subset.rfl).2.symm⟩
  obtain ⟨hi, hj⟩ := hg.integrable_parts b hV hφ hK
  refine ⟨hi, hj, ?_⟩
  have hint i := hg.integrable_parts b hV (hu i) (hcompact i)
  change (∫ p, A φ p ∂hg.volumeMeasure b) = -(∫ p, B φ p ∂hg.volumeMeasure b)
  rw [← show (fun p ↦ ∑ i, A (u i) p) = A φ from funext fun p ↦ (hs p).1,
    ← show (fun p ↦ ∑ i, B (u i) p) = B φ from funext fun p ↦ (hs p).2,
    integral_finsetSum _ (fun i _ ↦ (hint i).1), integral_finsetSum _ (fun i _ ↦ (hint i).2),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hg.parts_on_chart b
    (chart_mem_maximalAtlas (idx i)) hV (hu i) (hcompact i) (hc i)

end Curvature
