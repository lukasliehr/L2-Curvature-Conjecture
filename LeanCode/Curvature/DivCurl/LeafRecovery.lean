import Curvature.DivCurl.LeafRecovery.Low
import Curvature.Sequence.IntrinsicCover

/-!
# Intrinsic orders on one complete hypersurface

Lemma 135.14, `st:fd206-1:leaf-recovery`. At zero use the div–curl
estimate directly. Positive orders use a controlled cover at the radius
fixed by the two low tests, independent of all higher observer sizes.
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
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
    {M : Type u} {Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    [ChartedSpace X M] [ChartedSpace H Y] [FiniteDimensional ℝ F]
    [IsManifold I ∞ M] [IsManifold J ∞ Y]
    {g : BilinearField J Y} {j : M → Y} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := X) g j T o)
    [T2Space M] [SecondCountableTopology M]

open Sequence.IntrinsicCover

variable [mM : MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
    {K B ν : ℝ} {m : ℕ}

def leafCost (m : ℕ) (K B : ℝ) (hv : 0 < ν) : ℝ :=
  if m = 0 then 11*K else intrinsicCost m (r₀ (11*K) hv) S N (11*K+B)

theorem leafCost_nonneg (m : ℕ) (hK : 0 ≤ K) (B : ℝ) (hv : 0 < ν) :
    0 ≤ leafCost m K B hv := by
  rw [leafCost]
  split
  · positivity
  · exact zero_le_one.trans (one_le_intrinsicCost _ _ _ _ _)

@[simp] theorem leafCost_zero (K B : ℝ) (hv : 0 < ν) : leafCost 0 K B hv = 11*K := rfl

theorem leaf_cover (hc : h.spatial.LengthComplete) (hK : 0 ≤ K) (hv : 0 < ν)
    (hvol : ENNReal.ofReal ν ≤ volumeRadius h.spatial 1)
    (hlow : h.spatial.intrinsicSize (h.k_smooth Initial.basis).coarea 0 ≤ ENNReal.ofReal K) :
    ∃ Z : Set M, Sequence.ControlledCover.{u,0,0,u} h.spatial (r₀ K hv) S N
      (fun p : Z => p.val) := by
  have he : mM = borel M := BorelSpace.measurable_eq
  subst mM
  exact cover hK hv (h.inducedData hc) hvol hlow ⟨(radius hK hv).1,le_rfl⟩

theorem leaf_recovery (hK : 0 ≤ K) (hB : 0 ≤ B) (hv : 0 < ν)
    (hc : h.spatial.LengthComplete) (c : h.spatial.CutoffSequence)
    (hvol : ENNReal.ofReal ν ≤ volumeRadius h.spatial 1)
    (hk : h.spatial.tensorLp b₀ 2 univ h.kTensor < ⊤)
    (hW : h.WSize b₀ 0 2 ≤ ENNReal.ofReal K)
    (hw : ∑ i ∈ Finset.range (m+1), h.WSize b₀ i 2 ≤ ENNReal.ofReal B) :
    h.spatial.intrinsicSize (h.k_smooth Initial.basis).coarea m ≤ ENNReal.ofReal (leafCost m K B hv) ∧
    (1 ≤ m → ∀ x, h.kLength x ≤ leafCost m K B hv) := by
  have hl := le_self_add.trans (h.low_recovery hK c hk hW)
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · exact ⟨hl,by simp⟩
  obtain ⟨Z,hc'⟩ := h.leaf_cover hc (by positivity) hv hvol hl
  have hi := h.intrinsic_size_le hc' c hm (by positivity) (h.input_recovery hK hB c hk hW hw)
  rw [leafCost,if_neg hm.ne']
  exact ⟨hi.1,fun _ => hi.2⟩

end Curvature.DivCurl.MaximalVacuum
