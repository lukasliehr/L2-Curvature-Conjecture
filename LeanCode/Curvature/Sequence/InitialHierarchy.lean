import Curvature.Sequence.InitialHierarchy.Adjacent
import Curvature.Sequence.InitialHierarchy.Interpolation

/-!
# Interpolation for geometric initial budgets

Lemma `st:remainder-flux:initial-hierarchy`. The two fields are the
Ricci tensor and the first covariant derivative of the given two-tensor.
The latter need not be symmetric. All powers below are powers of the
real values of finite norms. In particular at the endpoints the zero
power is one.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Sequence.InitialHierarchy

open Harmonic (X volumeMeasure)
open Tensor Tensor.WeightedContractions
open DivCurl (Frame frame_nonempty sum_tuples_succ)
open DivCurl.Recovery.Current (traces_add traces_ortho regular_traces covAlong_traces)

local notation "S" => 𝓘(ℝ,X)
local notation "b₀" => Initial.basis

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold S ∞ M]
    {g : BilinearField S M} (hg : IsRiemannian S g)

variable {k : Field X M 0 2} (hk : RegularOn b₀ ∞ k univ)

theorem ricci_regular (i : ℕ) : RegularOn b₀ ∞ (hg.ricciJetTensor i) univ := by
  induction i with
  | zero => exact DivCurl.Recovery.Commute.ricci_regular hg
  | succ i ih =>
    rw [hg.ricciJetTensor_succ b₀ i]
    exact smooth_covariantDerivative hg.toSmoothMetric isOpen_univ ih

theorem form_regular (i : ℕ) : RegularOn b₀ ∞ (hg.covJets hk.coarea i) univ := by
  induction i with
  | zero => exact hk
  | succ i ih =>
    rw [hg.covJets_succ hk.coarea i]
    exact smooth_covariantDerivative hg.toSmoothMetric isOpen_univ ih

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

def term (i : ℕ) :=
  hg.tensorL2 (hg.ricciJetTensor i) + hg.tensorL2 (hg.covJets hk.coarea (i+1))

def D (ε : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ε + ∑ i ∈ Finset.range (j+1), term hg hk i

theorem D_intrinsic (K : BilinearField S M) (hK : RegularOn b₀ ∞ (ofFormField K) univ)
    (ε : ℝ) (j : ℕ) : D hg hK ε j = ENNReal.ofReal ε + hg.intrinsicSize hK.coarea j := rfl

theorem D_mono (ε : ℝ) : Monotone (D hg hk ε) := by
  intro i j hij
  exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hij)) (fun _ _ _ => zero_le))

theorem D_lower (ε : ℝ) (j : ℕ) : ENNReal.ofReal ε ≤ D hg hk ε j := le_self_add

variable {m : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hf : ∀ j ≤ m, D hg hk ε j < ⊤)

include hf in
theorem finite_term {i : ℕ} (hi : i ≤ m) : term hg hk i < ⊤ :=
  (Finset.single_le_sum_of_canonicallyOrdered (f := term hg hk)
    (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans_lt (le_add_self.trans_lt (hf i hi))

include hε hf in
theorem D_real {j : ℕ} (hj : j ≤ m) :
    (D hg hk ε j).toReal = budget ε (fun i => (term hg hk i).toReal) j := by
  have ht (i) (hi : i ∈ Finset.range (j+1)) :=
    (finite_term hg hk hf ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj)).ne
  rw [D,ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.mpr ht),
    ENNReal.toReal_ofReal hε,ENNReal.toReal_sum ht]
  rfl

variable [T2Space M] (hc : hg.LengthComplete)

include hc hf in
theorem term_adjacent (i : ℕ) (hi : i+2 ≤ m) :
    (term hg hk (i+1)).toReal ^ 2 ≤ √3 * (term hg hk i).toReal * (term hg hk (i+2)).toReal := by
  have ht {j} (hj : j ≤ m) := ENNReal.add_lt_top.mp (finite_term hg hk hf hj)
  have h₀ := ht (j := i) (by omega)
  have h₁ := ht (j := i+1) (by omega)
  have h₂ := ht hi
  rw [term,term,term,ENNReal.toReal_add h₁.1.ne h₁.2.ne,
    ENNReal.toReal_add h₀.1.ne h₀.2.ne,ENNReal.toReal_add h₂.1.ne h₂.2.ne]
  refine add_adjacent ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ?_ ?_
  · have h₁' := h₁.1
    have h₂' := h₂.1
    rw [hg.ricciJetTensor_succ b₀ (i+1),hg.ricciJetTensor_succ b₀ i] at h₂' ⊢
    rw [hg.ricciJetTensor_succ b₀ i] at h₁'
    exact adjacent hg hc (ricci_regular hg i) h₀.1 h₁' h₂'
  · have h₁' := h₁.2
    have h₂' := h₂.2
    rw [hg.covJets_succ hk.coarea (i+2),hg.covJets_succ hk.coarea (i+1)] at h₂' ⊢
    rw [hg.covJets_succ hk.coarea (i+1)] at h₁'
    exact adjacent hg hc (form_regular hg hk (i+1)) h₀.2 h₁' h₂'

include hε hf in
theorem initial_hierarchy (hm : 1 ≤ m)
    (hc : ∀ p : M, letI := hg.componentMetric p; CompleteSpace (connectedComponent p)) :
    Monotone (D hg hk ε) ∧ (∀ i, ENNReal.ofReal ε ≤ D hg hk ε i) ∧
    (∀ j, 1 ≤ j → j ≤ m → ∀ r ≤ j,
      (D hg hk ε r).toReal ≤ L j * (D hg hk ε 0).toReal ^ (1-(r:ℝ)/j) *
        (D hg hk ε j).toReal ^ ((r:ℝ)/j)) ∧
    (∀ a b : ℕ, a+b ≤ m →
      (D hg hk ε a).toReal * (D hg hk ε b).toReal ≤
        L m ^ 2 * (D hg hk ε 0).toReal * (D hg hk ε (a+b)).toReal) ∧
    ∀ j, 1 ≤ j → j ≤ m → ∀ r ≤ j,
      (D hg hk ε r).toReal ≤ Kint m * (D hg hk ε 0).toReal ^ (1-(r:ℝ)/j) *
        (D hg hk ε j).toReal ^ ((r:ℝ)/j) := by
  have ha := term_adjacent hg hk hf (DistanceCutoffs.complete_of_components hg hc)
  have hn : ∀ i, 0 ≤ (term hg hk i).toReal := fun _ => ENNReal.toReal_nonneg
  have hd {j} (hj : j ≤ m) := D_real hg hk hε hf hj
  have h₀ := hd (Nat.zero_le 1 |>.trans hm)
  refine ⟨D_mono hg hk ε,D_lower hg hk ε,?_,?_,?_⟩
  · intro j hj hJ r hr
    rw [hd (hr.trans hJ),h₀,hd hJ]
    exact interpolation hε hn ha hj hJ hr
  · intro a b hab
    rw [hd ((Nat.le_add_right a b).trans hab),hd ((Nat.le_add_left b a).trans hab),h₀,hd hab]
    exact product hε hn ha hab
  · intro j hj hJ r hr
    rw [hd (hr.trans hJ),h₀,hd hJ]
    exact interpolation_coarse hε hn ha hj hJ hr

theorem intrinsic_product {k : BilinearField S M}
    (hk : RegularOn b₀ ∞ (ofFormField k) univ) (hc : hg.LengthComplete)
    (hm : 1 ≤ m) (hf : hg.intrinsicSize hk.coarea m < ⊤)
    {a b : ℕ} (hab : a+b ≤ m) :
    (hg.intrinsicSize hk.coarea a).toReal * (hg.intrinsicSize hk.coarea b).toReal ≤
      L m ^ 2 * (hg.intrinsicSize hk.coarea 0).toReal *
        (hg.intrinsicSize hk.coarea (a+b)).toReal := by
  have he (j) : D hg hk 0 j = hg.intrinsicSize hk.coarea j := by
    rw [D_intrinsic,ENNReal.ofReal_zero,zero_add]
  have hh : ∀ j ≤ m, D hg hk 0 j < ⊤ := fun j hj =>
    (he j).trans_lt ((hg.intrinsicSize_mono hk.coarea hj).trans_lt hf)
  have hn : ∀ i, 0 ≤ (term hg hk i).toReal := fun _ => ENNReal.toReal_nonneg
  have hd {j} (hj : j ≤ m) :
      (hg.intrinsicSize hk.coarea j).toReal = budget 0 (fun i => (term hg hk i).toReal) j := by
    rw [← he,D_real hg hk le_rfl hh hj]
  rw [hd ((Nat.le_add_right a b).trans hab),hd ((Nat.le_add_left b a).trans hab),
    hd ((Nat.zero_le 1).trans hm),hd hab]
  exact product le_rfl hn (term_adjacent hg hk hh hc) hab

theorem P_product (D : MaximalData) {m a b : ℕ}
    (hm : 1 ≤ m) (hf : D.P m < ⊤) (hab : a+b ≤ m) :
    (D.P a).toReal * (D.P b).toReal ≤ L m ^ 2 * (D.P 0).toReal * (D.P (a+b)).toReal :=
  intrinsic_product D.metric D.k_regular D.complete hm hf hab

end Curvature.Sequence.InitialHierarchy
