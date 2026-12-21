import Curvature.Registration.BoostDerivatives.Level

/-!
# The derivatives of the boost between two clocks

Part 6, Lemma 32.25 (`st:fd034-2:boost-derivatives`). The first
version tests the clock kernels, without assuming that levels have
been constructed. The second computes both inequalities on actual
immersed levels, including those at the faces.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Boost

open DivCurl
open Harmonic (X)

variable {E F H K M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {g : BilinearField I M} {h : BilinearField J N} {t : M → ℝ} {τ : N → ℝ}
    {U : Set M} {Φ : M → N} {p : M}
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold J ∞ N]

theorem boost_derivatives (hg : IsLorentzian I g) (hh : IsLorentzian J h)
    (hd : finrank ℝ E = 4) (hd' : finrank ℝ F = 4)
    (o : TimeOrientation I g) (o' : TimeOrientation J h)
    (ht : SmoothScalar I t) (hτ : SmoothScalar J τ)
    (htime : ∀ q, clockSquare I g t q < 0) (htime' : ∀ q, clockSquare J h τ q < 0)
    (hpast : ∀ q, o.future q (-gradient I g t q)) (hpast' : ∀ q, o'.future q (-gradient J h τ q))
    (hΦ : IsometryOn I J g h U Φ) (hp : p ∈ U)
    (hf : ∀ v, o.future p v → o'.future (Φ p) (mfderiv I J Φ p v))
    (hν : value I J g h t τ Φ p ≤ 5/4) :
    Nonempty (ClockFrame I g t p) ∧ Nonempty (ClockFrame J h τ (Φ p)) ∧
    ∀ (b : ClockFrame I g t p) (c : ClockFrame J h τ (Φ p)),
      let a := b.length (mvfderiv I (Real.log ∘ lapse I g t) p).toLinearMap
      let a' := c.length (mvfderiv J (Real.log ∘ lapse J h τ) (Φ p)).toLinearMap
      let k := blockNorm (b.second (hg.vectorDerivative (normal I g t) p).toLinearMap)
      let k' := blockNorm (c.second (hh.vectorDerivative (normal J h τ) (Φ p)).toLinearMap)
      let dν := mvfderiv I (value I J g h t τ Φ) p
      |dν (normal I g t p)| ≤ 2 * (a + a' + k') ∧
      b.length dν.toLinearMap ≤ 2 * (k + a' + k') :=
  ⟨frame_nonempty hg hd (htime _),frame_nonempty hh hd' (htime' _),
    derivatives hg hh (hd.trans hd'.symm) ht hτ htime htime' hΦ hp
      ⟨zero_le_one.trans (one_le hh o o' htime htime' hpast hpast' hΦ hp hf),hν⟩⟩

local notation "S" => 𝓘(ℝ,X)
variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [ChartedSpace X P] [ChartedSpace X Q] [IsManifold S ∞ P] [IsManifold S ∞ Q]
    {j : P → M} {j' : Q → N} {x : P} {y : Q} {s r : ℝ}

theorem leaf_derivatives (hg : IsLorentzian I g) (hh : IsLorentzian J h)
    (hd : finrank ℝ E = 4) (hd' : finrank ℝ F = 4)
    (ht : SmoothScalar I t) (hτ : SmoothScalar J τ)
    (htime : ∀ q, clockSquare I g t q < 0) (htime' : ∀ q, clockSquare J h τ q < 0)
    (hj : MDifferentiableAt S I j x) (hj' : MDifferentiableAt S J j' y)
    (hc : ∀ q, t (j q) = s) (hc' : ∀ q, τ (j' q) = r)
    (hs : IsRiemannian S (inducedField S I j g)) (hs' : IsRiemannian S (inducedField S J j' h))
    (hΦ : IsometryOn I J g h U Φ) (hp : j x ∈ U) (hy : j' y = Φ (j x))
    (hν : value I J g h t τ Φ (j x) ∈ Icc 0 (5/4)) :
    let ν := value I J g h t τ Φ
    |mvfderiv I ν (j x) (normal I g t (j x))| ≤
      2 * (logLength hs t x + logLength hs' τ y + secondLength hh hs' τ y) ∧
    hs.differentialNorm (ν ∘ j) x ≤
      2 * (secondLength hg hs t x + logLength hs' τ y + secondLength hh hs' τ y) := by
  obtain ⟨B,hb,hk,hB⟩ := level_lengths hg hd ht htime hj hc hs
  have hl := level_lengths hh hd' hτ htime' hj' hc' hs'
  rw [hy] at hl
  obtain ⟨C,hc,hk',_⟩ := hl
  have hdv := derivatives hg hh (hd.trans hd'.symm) ht hτ htime htime' hΦ hp hν B C
  have hu := smoothAt hg.toSmoothMetric hh.toSmoothMetric (hd.trans hd'.symm)
    ht hτ htime htime' hΦ hp
  dsimp only at hdv
  rw [hb,hc,hk,hk',hB _ (hu.mdifferentiableAt (by simp))] at hdv
  exact hdv

end Curvature.Registration.Boost
