import Curvature.Sequence.DistanceCutoffs.Weights
import Curvature.Analysis.Partition

/-!
# Smooth approximation of compactly supported Lipschitz cutoffs

Use a finite partition near the support. Multiplication by the initial
function kills the derivative of the sum of the weights everywhere.
The remaining weighted errors are controlled by the prescribed accuracy.

See `st:sequence:distance-cutoffs`.
-/

open Filter Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Sequence.DistanceCutoffs

open Atlas

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {g : BilinearField 𝓘(ℝ,E) M}

local notation "I₀" => 𝓘(ℝ,E)

variable [T2Space M] [SecondCountableTopology M] (hg : IsRiemannian 𝓘(ℝ,E) g)

include hg

theorem smooth_approximation {w : M → ℝ} {L : ℝ} (hL : 0 < L)
    (hk : HasCompactSupport w) (hb : ∀ p, w p ∈ Icc (0:ℝ) 1)
    (hl : ∀ x y, hg.edist x y ≠ ⊤ → |w x - w y| ≤ L * (hg.edist x y).toReal) :
    ∃ χ : M → ℝ, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      (∀ p, χ p ∈ Icc (0:ℝ) 1 ∧ |χ p - w p| ≤ L) ∧
      ∀ p v, |mvfderiv I₀ χ p v| ≤ (3 * L) * Real.sqrt (g p v v) := by
  choose C hc using patch hg
  have hc' : tsupport w ⊆ ⋃ p, (C p).χ.source := fun p _ => mem_iUnion.mpr ⟨p,hc p⟩
  obtain ⟨n,j,ρ,_,hr,hk',ht,W,ho,hs,he⟩ := finite_smooth_partition I₀ hk
    (fun p => (C p).χ.source) (fun _ => OpenPartialHomeomorph.open_source _) hc'
  choose d hd hd' using fun i => differential_bound hg (ρ i).contMDiff (hk' i).1
  let D := ∑ i, d i
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => hd i
  let δ := L / (2 * (1+D))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : 2*δ*(1+D) = L := by unfold δ; field_simp
  have hδ₁ : 2*δ ≤ L := by nlinarith
  have hδ₂ : 2*δ*D ≤ L := by nlinarith
  choose u hu hu' hv hv' using fun i => (C (j i)).weighted hg
    (ρ i).contMDiff (hk' i).1 (hk' i).2 (fun p => (hr i p).1) (hd i) (hd' i) hL hb hl hδ
  let χ := fun p => ∑ i, u i p
  have hχ : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ χ := ContMDiff.sum fun i _ => hu i
  refine ⟨χ,hχ,?_,?_,?_⟩
  · have H := isCompact_iUnion (fun i => (show IsCompact (tsupport (u i)) from hu' i))
    apply HasCompactSupport.of_support_subset_isCompact H
    intro p hp
    by_contra hn
    exact hp (Finset.sum_eq_zero fun i _ => image_eq_zero_of_notMem_tsupport
      (fun hh => hn (mem_iUnion.mpr ⟨i,hh⟩)))
  · intro p
    have H : (∑ i, ρ i p) * w p = w p := by
      by_cases hp : p ∈ tsupport w
      · rw [he p (hs hp),one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hp,mul_zero]
    refine ⟨⟨Finset.sum_nonneg (fun i _ => (hv i p).1),
      (Finset.sum_le_sum (fun i _ => (hv i p).2.1)).trans (ht p)⟩,?_⟩
    change |(∑ i, u i p) - w p| ≤ L
    calc
      _ = |∑ i, (u i p - ρ i p * w p)| := by
        rw [Finset.sum_sub_distrib,← Finset.sum_mul,H]
      _ ≤ ∑ i, ρ i p * (2*δ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => (hv i p).2.2))
      _ ≤ L := by rw [← Finset.sum_mul]; exact (mul_le_of_le_one_left (by positivity) (ht p)).trans hδ₁
  · intro p v
    have H : w p * (∑ i, mvfderiv I₀ (ρ i) p v) = 0 := by
      by_cases hp : p ∈ tsupport w
      · have he' : (fun q => ∑ i, ρ i q) =ᶠ[𝓝 p] fun _ => (1:ℝ) :=
          (ho.eventually_mem (hs hp)).mono fun _ hq => he _ hq
        rw [action_of_local_sum (u := fun i => ρ i)
          (fun i => (ρ i).contMDiff.of_le (by simp)) he' v,mvfderiv_const,zero_apply,mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hp,zero_mul]
    have hsum : (∑ i, mvfderiv I₀ (u i) p v) = mvfderiv I₀ χ p v :=
      action_of_local_sum (u := u) (fun i => (hu i).of_le (by simp)) EventuallyEq.rfl v
    calc
      _ = |∑ i, (mvfderiv I₀ (u i) p v - w p * mvfderiv I₀ (ρ i) p v)| := by
        rw [Finset.sum_sub_distrib,← Finset.mul_sum,H,sub_zero,hsum]
      _ ≤ ∑ i, (ρ i p * (2*L) + (2*δ)*d i) * Real.sqrt (g p v v) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hv' i p v)
      _ ≤ _ := by
        rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        change (∑ i, ρ i p) * (2*L) + 2*δ*D ≤ 3*L
        linarith [mul_le_of_le_one_left (by positivity : 0 ≤ 2*L) (ht p)]

end Curvature.Sequence.DistanceCutoffs
