import Curvature.DivCurl.Recovery.Initial
import Curvature.DivCurl.Recovery.Current
import Curvature.DivCurl.Recovery.CurvatureEstimates

/-!
# One step of the intrinsic induction

For `st:a21-intrinsic-recovery:bounds`, apply the current with the
first original slot of k as its input. The newly recovered sixth norm
is used immediately to obtain the pointwise bound one order lower.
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


variable [T2Space M] {ι : Type v} {p : ι → M}
    {n : ℕ} {r S N L D : ℝ} (cover : Sequence.ControlledCover.{u,0,0,v} h.spatial r S N p)
    (c : h.spatial.CutoffSequence)

open Recovery.Current (recoveryBound one_le_recoveryBound)

def derivativeCost (n : ℕ) (r S N L : ℝ) :=
  recoveryBound (2+n) r S N (max L (rhsCost n L))

def stepCost (n : ℕ) (r S N L : ℝ) :=
  let D := derivativeCost n r S N L
  max (max L D) (S * (r ^ (-(1/2:ℝ)) * L + r ^ (1/2:ℝ) * D))

theorem le_stepCost (n : ℕ) (r S N L : ℝ) : L ≤ stepCost n r S N L :=
  (le_max_left _ _).trans (le_max_left _ _)

include cover c in
theorem recover_next (hk : h.JetControl n L) (hu : h.AmbientControl (n+1) L)
    (hr : h.spatial.tensorLp b₀ 2 univ (h.spatial.jetTensor 0) ≤ ENNReal.ofReal L) :
    let μ := h.spatial.spatialVolume b₀
    let D := ENNReal.ofReal (derivativeCost n r S N L)
    eLpNorm (h.kJetLength (n+2)) 2 μ ≤ D ∧ eLpNorm (h.kJetLength (n+1)) 6 μ ≤ D ∧
      eLpNorm (h.kJetLength (n+1)) 4 μ ≤ D := by
  let A := max L (rhsCost n L)
  have he : ENNReal.ofReal L ≤ ENNReal.ofReal A := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hf : h.spatial.tensorLp b₀ 2 univ
      (h.spatial.covJets (h.k_smooth Initial.basis).coarea (n+1)) ≤ ENNReal.ofReal A := by
    rw [IsRiemannian.tensorLp,h.spatial.scalarLp_univ]
    exact (hk.two n le_rfl).trans he
  have hb := Recovery.Current.recover cover c (n := 2+n) (d := rhs h n) (L := A)
    (input (n+1))
    (jets_regular _ (h.k_smooth Initial.basis) (n+1)) (hk.nonneg.trans (le_max_left _ _))
    hf (hr.trans he) (h.measurable_rhs n)
    ((h.rhs_two hk hu).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
    (fun _ e w => (bounds h n e w).1) (fun _ e i j w => (bounds h n e w).2 i j)
  simp only [IsRiemannian.tensorLp,IsRiemannian.scalarLp_univ] at hb
  rw [← IsRiemannian.covJets_succ] at hb
  exact hb

include cover in
private theorem jet_pointwise (hk : h.JetControl n L) (hD : 0 ≤ D)
    (hd : eLpNorm (h.kJetLength (n+1)) 6 (h.spatial.spatialVolume b₀) ≤ ENNReal.ofReal D)
    (x : M) : h.kJetLength n x ≤ S * (r ^ (-(1/2:ℝ)) * L + r ^ (1/2:ℝ) * D) := by
  have hS := zero_le_one.trans cover.sobolev
  have hr := cover.scale.1
  have hL := hk.nonneg
  have hp := cover.tensor_pointwise (jets_regular h.spatial (h.k_smooth Initial.basis) n) x
  rw [← IsRiemannian.covJets_succ] at hp
  simp only [IsRiemannian.tensorLp,IsRiemannian.scalarLp_univ] at hp
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul hS,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
  exact hp.trans (mul_le_mul_right (add_le_add (mul_le_mul_right (hk.six _ le_rfl) _)
    (mul_le_mul_right hd _)) _)

include cover c in
theorem advance (hk : h.JetControl n L) (hu : h.AmbientControl (n+1) L)
    (hr : h.spatial.tensorLp b₀ 2 univ (h.spatial.jetTensor 0) ≤ ENNReal.ofReal L) :
    h.JetControl (n+1) (stepCost n r S N L) := by
  obtain ⟨h₂,h₆,h₄⟩ := h.recover_next cover c hk hu hr
  have hd : 0 ≤ derivativeCost n r S N L := zero_le_one.trans (one_le_recoveryBound _ _ _ _ _)
  have hp := h.jet_pointwise cover hk hd h₆
  have hD : derivativeCost n r S N L ≤ stepCost n r S N L :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hk' := hk.enlarge le_rfl (le_stepCost n r S N L)
  refine ⟨hk'.nonneg,?_,?_,?_,?_⟩
  · intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl|hi
    · exact h₂.trans (ENNReal.ofReal_le_ofReal hD)
    · exact hk'.two i (Nat.le_of_lt_succ hi)
  · intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl|hi
    · exact h₄.trans (ENNReal.ofReal_le_ofReal hD)
    · exact hk'.four i (Nat.le_of_lt_succ hi)
  · intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl|hi
    · exact h₆.trans (ENNReal.ofReal_le_ofReal hD)
    · exact hk'.six i (Nat.le_of_lt_succ hi)
  · intro i hi x
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
    · exact (hp x).trans (le_max_right _ _)
    · exact hk'.sup _ hi x

end Curvature.DivCurl.MaximalVacuum
