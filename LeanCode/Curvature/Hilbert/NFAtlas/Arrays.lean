import Curvature.Hilbert.NFAtlas.Time

/-!
# Summing array entries and weak partials

For Lemma 6.36 take the Euclidean norm over each array before
summing the derivative orders and chart labels. Classical partials
supply the weak derivatives on each open domain.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X metricMatrix volumeMeasure)
open Green (Comparison closedTail endCore endTail covectorLength)
open Weighted (exterior Region)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
open Extension.Classical (Wnorm MemW classicalPartial MatArray)
open Weighted (JetIndex vol Index)
open Sobolev (classicalGradient)

namespace NFAtlas
open Mixed (derivs unitIndex subindices binomial)
open Weighted (degree)
open Sobolev (axis)

section Arrays

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Region} {K : ℝ} {q N : ℕ}

theorem array_bound {u : X → PiLp 2 (fun _ : ι => E)}
    (hu : ContinuousOn u D)
    (_hk : 0 ≤ K) (h : ∀ i, eLpNorm (fun x => u x i) 2 (vol D) ≤ ENNReal.ofReal K) :
    eLpNorm u 2 (vol D) ≤ ENNReal.ofReal (Fintype.card ι * K) := by
  let v (i : ι) (x : X) := ‖u x i‖
  have hm (i : ι) : AEStronglyMeasurable (v i) (vol D) := by
    let P : PiLp 2 (fun _ : ι => E) →L[ℝ] E := PiLp.proj 2 _ i
    exact (P.continuous.comp_continuousOn hu).norm.aestronglyMeasurable D.isOpen.measurableSet
  have hl : eLpNorm u 2 (vol D) ≤ eLpNorm (∑ i, v i) 2 (vol D) := by
    refine eLpNorm_mono fun x => ?_
    have hn (i) : 0 ≤ v i x := norm_nonneg _
    rw [Finset.sum_apply,Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => hn i)]
    apply le_of_sq_le_sq _ (Finset.sum_nonneg fun i _ => hn i)
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hn i
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  refine hl.trans ((eLpNorm_sum_le (f := v) (fun i _ => hm i) (by norm_num)).trans ?_)
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ => (eLpNorm_norm _).trans_le (h i)

def count (N q : ℕ) (K : ℝ) :=
  (↑(N+1:ℕ) : ℝ) * (Fintype.card (JetIndex q) * K)

theorem count_nonneg (N q : ℕ) (hk : 0 ≤ K) : 0 ≤ count N q K := by
  unfold count
  positivity

theorem chart_bound [FiniteDimensional ℝ E] (u : Fin (N+1) → X → E)
    (hu : ∀ i, ContDiffOn ℝ ∞ (u i) (Ω i)) (_hk : 0 ≤ K)
    (h : ∀ i, ∀ β : JetIndex q,
      eLpNorm (classicalPartial β.val (u i)) 2 (vol (Ω i)) ≤ ENNReal.ofReal K) :
    InH q u ∧ hSize q u ≤ ENNReal.ofReal (count N q K) := by
  letI := FiniteDimensional.complete ℝ E
  have hh (i) : Wnorm (Ω i) q 2 (u i) ≤ ENNReal.ofReal (Fintype.card (JetIndex q) * K) := by
    have hβ (β : JetIndex q) :
        eLpNorm (Weighted.derivative (Ω i) β.val (u i)) 2 (vol (Ω i)) ≤ ENNReal.ofReal K := by
      rw [eLpNorm_congr_ae (WaveAtlas.Spatial.derivative_formula (hu i) β.val)]
      exact h i β
    unfold Wnorm
    refine (Finset.sum_le_sum (s := Finset.univ) (fun β _ => hβ β)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  constructor
  · intro i
    have hv := Weighted.classical_localSobolev
      ((hu i).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl q))
    exact ⟨by norm_num,hv.weak,(hh i).trans_lt ENNReal.ofReal_lt_top⟩
  · refine (Finset.sum_le_sum (fun i _ => hh i)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,count,
      ENNReal.ofReal_mul (Nat.cast_nonneg (N+1)),ENNReal.ofReal_natCast]

end Arrays

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ}
    [MeasurableSpace M] [BorelSpace M] {A : Atlas M N} {d : ℝ} (F : Family A 0 d 0)
    (t : ℝ) (ht : t ∈ Icc 0 d) (i : Fin (N+1))
    {m q : ℕ} {B W : ℝ} {x : X} {α : Index}

include ht in
theorem kArray_smooth : ContDiffOn ℝ ∞ (A.form (F.k t) i) (Ω i) :=
  (contDiffOn_piLp 2).mpr fun j => (k_smooth F t ht i j.1 j.2).mono (A.subset i)

include ht in
theorem dn_smooth : ContDiffOn ℝ ∞ (A.df (F.n t) i) (Ω i) :=
  (contDiffOn_piLp 2).mpr fun j =>
    part_regular (Ω i).isOpen ((n_smooth F t ht i).mono (A.subset i)) j

include ht in
theorem k_array (h : F.Limited q W) (hB : 1 ≤ B) (hi : Inputs F q B)
    (hα : degree α ≤ q) :
    eLpNorm (classicalPartial α (A.form (F.k t) i)) 2 (vol (Ω i)) ≤
      ENNReal.ofReal (Fintype.card (Fin 3 × Fin 3) * kSize q W B) := by
  have hs := kArray_smooth F t ht i
  refine array_bound (regular (Ω i).isOpen hs α).continuousOn (kSize_nonneg _ _ hB) ?_
  intro ab
  refine (eLpNorm_congr_ae ?_).trans_le (k_two F t ht i ab.1 ab.2 h hB hi hα)
  filter_upwards [ae_restrict_mem (Ω i).isOpen.measurableSet] with x hx
  exact (partial_post (Ω i).isOpen hs (EuclideanSpace.proj ab) α hx).symm

include ht in
theorem dn_array (h : F.Limited q W) (hB : 1 ≤ B) (hi : Inputs F q B)
    (hα : degree α ≤ q) :
    eLpNorm (classicalPartial α (A.df (F.n t) i)) 2 (vol (Ω i)) ≤
      ENNReal.ofReal (Fintype.card (Fin 3) * nSize q W B) := by
  have hs := dn_smooth F t ht i
  refine array_bound (regular (Ω i).isOpen hs α).continuousOn (nSize_nonneg _ _ hB) ?_
  intro a
  refine (eLpNorm_congr_ae ?_).trans_le (n_two F t ht i a h hB hi hα)
  filter_upwards [ae_restrict_mem (Ω i).isOpen.measurableSet] with x hx
  exact (partial_post (Ω i).isOpen hs (PiLp.proj 2 _ a) α hx).symm

include ht in
theorem dg_array (h : F.Limited q W) (hB : 1 ≤ B) (hi : Inputs F q B)
    (hα : degree α ≤ q) :
    eLpNorm (classicalPartial α (A.first (F.g t) i)) 2 (vol (Ω i)) ≤
      ENNReal.ofReal (Fintype.card (Fin 3) * (Fintype.card (Fin 3 × Fin 3) * gSize q W B)) := by
  have hs := (regular (Ω i).isOpen (first_smooth F t ht i) α).continuousOn
  have hc := gSize_nonneg q h.one hB
  refine array_bound hs (mul_nonneg (Nat.cast_nonneg _) hc) ?_
  intro l
  let L : Sobolev.Gradient 3 MatArray →L[ℝ] MatArray := PiLp.proj 2 _ l
  refine array_bound (L.continuous.comp_continuousOn hs) hc ?_
  intro ab
  refine (eLpNorm_congr_ae ?_).trans_le (metric_two F t ht i ab.1 ab.2 h hB hi hα l)
  filter_upwards [ae_restrict_mem (Ω i).isOpen.measurableSet] with x hx
  exact (projected F t ht i ab.1 ab.2 α l hx).symm

end NFAtlas
end Curvature.ClassicalLapse
