import Curvature.Hilbert.NFAtlas.Basic
import Curvature.Hilbert.NFAtlas.Covariant
import Curvature.Hilbert.CovariantProducts.Regular

/-!
# Pointwise and square-integrable weights for the chart estimates

Only positive lapse derivative orders occur in the lapse weight.
In particular its square-integrability does not use a global
integrability assumption on the lapse itself.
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

open Tensor (Field RegularOn)

section Sum

variable {ι : Type*} [Fintype ι] {D : Region} {B : ℝ}
    {f : ι → X → ℝ}

theorem size_sum (h : ∀ i, Bounded D B (f i)) (hs : ∀ i, ContinuousOn (f i) D)
    (_hB : 0 ≤ B) :
    Bounded D (Fintype.card ι * B) (fun x => ∑ i, f i x) := by
  constructor
  · intro x hx
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => (h i).1 x hx)).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  · have hm (i) (_hi : i ∈ Finset.univ) := (hs i).aestronglyMeasurable
      (μ := volume) D.isOpen.measurableSet
    rw [show (fun x => ∑ i, f i x) = ∑ i, f i by ext; simp]
    refine (eLpNorm_sum_le hm (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
      ((Finset.sum_le_sum (fun i _ => (h i).2)).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]

theorem norm_bounded {E : Type*} [NormedAddCommGroup E] {u : X → E}
    (hu : Bounded D B u) : Bounded D B (fun x => ‖u x‖) := by
  exact ⟨fun x hx => (norm_norm _).trans_le (hu.1 x hx), (eLpNorm_norm _).trans_le hu.2⟩

end Sum

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ}
    [MeasurableSpace M] [BorelSpace M] {A : Atlas M N} {d : ℝ} (F : Family A 0 d 0)
    (t : ℝ) (ht : t ∈ Icc 0 d) (i : Fin (N+1))
    {m q : ℕ} {B W : ℝ} {x : X}

def kWeight (q : ℕ) (x : X) :=
  ∑ j : Fin (q+2), ‖A.components (F.kt t ht j.val) i x‖

def nWeight (q : ℕ) (x : X) :=
  ∑ j : Fin (q+1), ‖A.components (F.nt t ht (j.val+1)) i x‖

theorem kWeight_nonneg (q : ℕ) (x : X) : 0 ≤ kWeight F t ht i q x :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem nWeight_nonneg (q : ℕ) (x : X) : 0 ≤ nWeight F t ht i q x :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

omit [MeasurableSpace M] [BorelSpace M] in
theorem components_regular {r : ℕ} {T : Field X M 0 r}
    (hT : RegularOn Initial.basis ∞ T univ) :
    ContDiffOn ℝ ∞ (A.components T i) (Ω i) :=
  (contDiffOn_piLp 2).mpr fun j => (hT _ (A.atlas i) j.1 j.2).mono
    (fun _ hx => ⟨A.subset i hx,trivial⟩)

theorem kRegular (j : ℕ) :
    RegularOn Initial.basis ∞ (F.kt t ht j) univ :=
  Hilbert.jets_regular (F.metric t ht) (F.k_regular t ht) j

theorem nRegular (j : ℕ) :
    RegularOn Initial.basis ∞ (F.nt t ht j) univ :=
  Hilbert.Commuted.jet_regular (F.metric t ht) (F.n_smooth t ht) j

theorem kWeight_bounded (h : Inputs F q B) (hB : 1 ≤ B) :
    Bounded (Ω i) ((↑(q+2:ℕ) : ℝ)*B) (kWeight F t ht i q) := by
  have hh (j : Fin (q+2)) := norm_bounded ((h t ht i).1 j.val (by omega))
  unfold kWeight
  simpa only [Fintype.card_fin] using! size_sum hh
    (fun j => (components_regular (A := A) i (kRegular F t ht j)).continuousOn.norm)
    (zero_le_one.trans hB)

theorem nWeight_bounded (h : Inputs F q B) (hB : 1 ≤ B) :
    Bounded (Ω i) ((↑(q+1:ℕ) : ℝ)*B) (nWeight F t ht i q) := by
  have hh (j : Fin (q+1)) := norm_bounded ((h t ht i).2 (j.val+1) (by omega) (by omega))
  unfold nWeight
  simpa only [Fintype.card_fin] using! size_sum hh
    (fun j => (components_regular (A := A) i (nRegular F t ht (j.val+1))).continuousOn.norm)
    (zero_le_one.trans hB)

omit [MeasurableSpace M] [BorelSpace M] in
theorem entry_le {r : ℕ} (T : Field X M 0 r) (j : Lower r) (x : X) :
    |component (A.chart i) T j x| ≤ ‖A.components T i x‖ :=
  PiLp.norm_apply_le (A.components T i x) (Fin.elim0,j)

theorem kEntries {j : ℕ} {w : ℝ}
    (h : ∀ l ≤ m, ‖A.components (F.kt t ht (j+l)) i x‖ ≤ w) :
    EntriesBound (F.metric t ht) (A.chart i) x w m (F.kt t ht j) := by
  induction m generalizing j with
  | zero => exact fun u => (entry_le (A := A) i _ u x).trans (h 0 le_rfl)
  | succ m ih =>
    refine ⟨ih (fun l hl => h _ (by omega)),?_⟩
    rw [show Tensor.covariantDerivative Initial.basis (F.metric t ht).toSmoothMetric
      (F.kt t ht j) = F.kt t ht (j+1) from
        ((F.metric t ht).covJets_succ (F.k_regular t ht).coarea j).symm]
    apply ih
    intro l hl
    rw [add_right_comm j,add_assoc]
    exact h _ (by omega)

theorem nEntries {j : ℕ} {w : ℝ}
    (h : ∀ l ≤ m, ‖A.components (F.nt t ht (j+l)) i x‖ ≤ w) :
    EntriesBound (F.metric t ht) (A.chart i) x w m (F.nt t ht j) := by
  induction m generalizing j with
  | zero => exact fun u => (entry_le (A := A) i _ u x).trans (h 0 le_rfl)
  | succ m ih =>
    refine ⟨ih (fun l hl => h _ (by omega)),?_⟩
    apply ih (j := j+1)
    intro l hl
    rw [add_right_comm j,add_assoc]
    exact h _ (by omega)

end NFAtlas
end Curvature.ClassicalLapse
