import Curvature.DivCurl.Recovery.Step
import Curvature.Calculus.ScalarBound

/-!
# Intrinsic estimates by covariant commutation

Theorem 135.13, `st:a21-intrinsic-recovery:bounds`. The real bound is
defined solely in terms of the order, the cover parameters and the
single input size. The proof includes one derivative and zero data.
No second norm of k is needed.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold
noncomputable section

namespace Curvature.DivCurl.MaximalVacuum
open Tensor Tensor.WeightedContractions Recovery.Commute
open Harmonic (X)

universe u v
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "I" => 𝓘(ℝ,X)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M : Type u} {Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    [ChartedSpace X M] [ChartedSpace K Y] [FiniteDimensional ℝ F]
    [IsManifold I ∞ M] [IsManifold J ∞ Y]
    {g : BilinearField J Y} {j : M → Y} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := X) g j T o)
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]


/-- The bound after n applications of the current, starting with A. -/
def iterationCost (r S N A : ℝ) : ℕ → ℝ
  | 0 => A
  | n+1 => stepCost n r S N (iterationCost r S N A n)

theorem le_iterationCost (r S N A : ℝ) (n : ℕ) : A ≤ iterationCost r S N A n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (le_stepCost _ _ _ _ _)

def intrinsicCost (m : ℕ) (r S N B : ℝ) : ℝ :=
  let L := iterationCost r S N (startCost m r S N B) m
  ((m+1 : ℕ) : ℝ) * (ricciCost (m-1) L + L) + L

theorem one_le_intrinsicCost (m : ℕ) (r S N B : ℝ) : 1 ≤ intrinsicCost m r S N B := by
  let L := iterationCost r S N (startCost m r S N B) m
  have hl : 1 ≤ L := (one_le_startCost _ _ _ _ _).trans (le_iterationCost _ _ _ _ _)
  have := ricciCost_nonneg (m-1) L
  exact hl.trans (le_add_of_nonneg_left (mul_nonneg (by positivity)
    (add_nonneg this (zero_le_one.trans hl))))

variable {m n : ℕ} {r S N B L : ℝ}

/-- The exact spatial sum with respect to the completed measure. -/
def spatialSum (m : ℕ) : ℝ≥0∞ :=
  ∑ t ∈ Finset.range (m+1),
    (h.spatial.tensorLp b₀ 2 univ (h.spatial.ricciJetTensor t) +
      h.spatial.tensorLp b₀ 2 univ (h.spatial.covJets (h.k_smooth Initial.basis).coarea (t+1)))

theorem spatialSum_eq (m : ℕ) :
    h.spatialSum m = h.spatial.intrinsicSize (h.k_smooth Initial.basis).coarea m := by
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [IsRiemannian.intrinsicTerm, h.spatial.tensorLp_two_eq_tensorL2
    (h.spatial.regular_ricciJetTensor (chartExtensions_of_smooth contMDiff_id) Initial.basis t),
    h.spatial.tensorLp_two_eq_tensorL2 (h.spatial.covJets_regular _ (t+1))]

private theorem finish (hm : 1 ≤ m) (hk : h.JetControl m L) (hu : h.AmbientControl m L) :
    h.spatialSum m + (⨆ p, ENNReal.ofReal (h.kLength p)) ≤
      ENNReal.ofReal (((m+1 : ℕ) : ℝ) * (ricciCost (m-1) L + L) + L) := by
  have hL := hk.nonneg
  have hR := ricciCost_nonneg (m-1) L
  have hs : ∀ p, h.kLength p ≤ L := hk.sup 0 hm
  have h₀ := hk.enlarge (Nat.sub_le m 1) le_rfl
  have h₁ := hu.enlarge (show m-1+1 ≤ m by omega) le_rfl
  rw [ENNReal.ofReal_add (by positivity) hL]
  refine add_le_add ?_ (iSup_le fun p => ENNReal.ofReal_le_ofReal (hs p))
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,ENNReal.ofReal_add hR hL]
  refine le_trans (b := ∑ _t ∈ Finset.range (m+1), (ENNReal.ofReal (ricciCost (m-1) L) +
    ENNReal.ofReal L)) ?_ (by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul])
  refine Finset.sum_le_sum fun t ht => ?_
  have he := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  simp only [IsRiemannian.tensorLp,IsRiemannian.scalarLp_univ]
  exact add_le_add (h.ricci_two h₀ h₁ hs t (by omega)) (hk.two t he)

variable [T2Space M] {ι : Type v} {p : ι → M}
    (cover : Sequence.ControlledCover.{u,0,0,v} h.spatial r S N p)
    (c : h.spatial.CutoffSequence)

include cover c

theorem iterate (hB : 0 ≤ B) (hs : h.inputSize m ≤ ENNReal.ofReal B) (hn : n ≤ m) :
    let L := iterationCost r S N (startCost m r S N B) n
    h.JetControl n L ∧ h.AmbientControl m L ∧
      h.spatial.tensorLp b₀ 2 univ (h.spatial.jetTensor 0) ≤ ENNReal.ofReal L := by
  induction n with
  | zero => exact h.start cover c hB hs
  | succ n ih =>
    obtain ⟨hk,hu,hr⟩ := ih (Nat.le_of_succ_le hn)
    have hle := le_stepCost n r S N (iterationCost r S N (startCost m r S N B) n)
    exact ⟨h.advance cover c hk (hu.enlarge hn le_rfl) hr,
      hu.enlarge le_rfl hle,hr.trans (ENNReal.ofReal_le_ofReal hle)⟩

/-- **Theorem 135.13** with the literal pointwise supremum, also on
an empty carrier. The function `intrinsicCost` is at least one. -/
theorem intrinsic_bounds (hm : 1 ≤ m) (hB : 0 ≤ B)
    (hs : h.spatial.tensorLp b₀ 2 univ h.dkTensor +
      h.spatial.tensorLp b₀ 4 univ h.kTensor ^ 2 +
      ∑ i ∈ Finset.range (m+1), h.WSize b₀ i 2 ≤ ENNReal.ofReal B) :
    h.spatialSum m + (⨆ p, ENNReal.ofReal (h.kLength p)) ≤
      ENNReal.ofReal (intrinsicCost m r S N B) := by
  obtain ⟨hk,hu,_⟩ := h.iterate cover c hB hs le_rfl
  exact h.finish hm hk hu

/-- The version with Borel intrinsic size used by the next lemma. -/
theorem intrinsic_size_le (hm : 1 ≤ m) (hB : 0 ≤ B)
    (hs : h.inputSize m ≤ ENNReal.ofReal B) :
    h.spatial.intrinsicSize (h.k_smooth Initial.basis).coarea m ≤
      ENNReal.ofReal (intrinsicCost m r S N B) ∧
    ∀ x, h.kLength x ≤ intrinsicCost m r S N B := by
  have hb := h.intrinsic_bounds cover c hm hB hs
  rw [h.spatialSum_eq] at hb
  refine ⟨le_self_add.trans hb,fun x => ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (zero_le_one.trans (one_le_intrinsicCost _ _ _ _ _))).mp
  exact (le_iSup (fun y => ENNReal.ofReal (h.kLength y)) x).trans (le_add_self.trans hb)

end Curvature.DivCurl.MaximalVacuum
