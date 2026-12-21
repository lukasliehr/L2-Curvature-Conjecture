import Curvature.Registration.BoostDerivatives.Estimate
import Curvature.Registration.BoostDerivatives.Manifold
import Curvature.Connection.Setting.Scalar
import Curvature.Bel.LapseDeformation
import Curvature.Bel.ObserverFrame
import Curvature.Geometry.EmbeddedClock

/-!
# The clock kernels and the boost inequalities

Lemma 32.25 (`st:fd034-2:boost-derivatives`) for arbitrary smooth
temporal functions. Each frame belongs only to its base point. No
global foliation, vacuum condition or maximality is used.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Boost

open DivCurl

variable {E F H K M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {g : BilinearField I M} {h : BilinearField J N} {t : M → ℝ} {τ : N → ℝ}
    {U : Set M} {Φ : M → N} {p : M}
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold J ∞ N]

abbrev ClockFrame (I : ModelWithCorners ℝ E H) (g : BilinearField I M)
    (t : M → ℝ) (p : M) := Frame (g p).toBilinForm (normal I g t p)

omit [IsManifold I ∞ M] in
theorem frame_nonempty (hg : IsLorentzian I g) (hd : finrank ℝ E = 4)
    (hT : clockSquare I g t p < 0) : Nonempty (ClockFrame I g t p) := by
  obtain ⟨_,hb⟩ := Bel.lorentz_frame hg hd p
  obtain ⟨b,hb₀,hb'⟩ := hb.adapt (hg.symm p) (normal_unit hT)
  unfold ClockFrame
  rw [← hb₀]
  exact ⟨Frame.ofLorentz (hg.symm p) hb'⟩

theorem normal_derivative (hg : IsLorentzian I g) (ht : SmoothScalar I t)
    (htime : ∀ q, clockSquare I g t q < 0) (p : M) :
    NormalDerivative (g p).toBilinForm (normal I g t p)
      (hg.vectorDerivative (normal I g t) p).toLinearMap
      (mvfderiv I (Real.log ∘ lapse I g t) p).toLinearMap := by
  have hn := hg.smooth_lapse ht htime
  have hT := hg.smooth_normal ht htime
  have he (q : M) (X : TangentSpace I q) :
      g q (normal I g t q) X = -lapse I g t q * mvfderiv I t q X := by
    rw [normal,map_smul,smul_apply,smul_eq_mul,hg.gradient_pairing]
  have h := Bel.lapse_deformation hg ht hn (fun q => lapse_pos (htime q)) hT
    (fun q => normal_unit (htime q)) he p
  refine ⟨fun X => (h X 0 (map_zero _)).1,fun Z hz => (h 0 Z ?_).2.1⟩
  exact (h Z 0 (map_zero _)).2.2.mp ((hg.symm p _ _).trans hz)

/-- For any spatial frames the components are the spatial log lapse,
the signed second form and the restriction of the actual differential.
The lower bound on the boost follows from the future cones. -/
theorem derivatives (hg : IsLorentzian I g) (hh : IsLorentzian J h)
    (hd : finrank ℝ E = finrank ℝ F)
    (ht : SmoothScalar I t) (hτ : SmoothScalar J τ)
    (htime : ∀ q, clockSquare I g t q < 0) (htime' : ∀ q, clockSquare J h τ q < 0)
    (hΦ : IsometryOn I J g h U Φ) (hp : p ∈ U)
    (hν : value I J g h t τ Φ p ∈ Icc 0 (5/4))
    (b : ClockFrame I g t p) (c : ClockFrame J h τ (Φ p)) :
    let a := b.length (mvfderiv I (Real.log ∘ lapse I g t) p).toLinearMap
    let a' := c.length (mvfderiv J (Real.log ∘ lapse J h τ) (Φ p)).toLinearMap
    let k := blockNorm (b.second (hg.vectorDerivative (normal I g t) p).toLinearMap)
    let k' := blockNorm (c.second (hh.vectorDerivative (normal J h τ) (Φ p)).toLinearMap)
    let dν := mvfderiv I (value I J g h t τ Φ) p
    |dν (normal I g t p)| ≤ 2 * (a + a' + k') ∧
    b.length dν.toLinearMap ≤ 2 * (k + a' + k') :=
  estimate (L := (mfderiv I J Φ p).toLinearMap)
    (d := (mvfderiv I (value I J g h t τ Φ) p).toLinearMap)
    b c (normal_derivative hg ht htime _) (normal_derivative hh hτ htime' _)
    (surjective hg.toSmoothMetric hd hΦ hp) (hΦ.metric _ hp)
    (derivative hg.toSmoothMetric hh.toSmoothMetric hd
      (hg.smooth_normal ht htime) (hh.smooth_normal hτ htime') hΦ hp).2 hν

omit [FiniteDimensional ℝ E] in
theorem one_le (hh : IsLorentzian J h) (o : TimeOrientation I g) (o' : TimeOrientation J h)
    (htime : ∀ q, clockSquare I g t q < 0) (htime' : ∀ q, clockSquare J h τ q < 0)
    (ht : ∀ q, o.future q (-gradient I g t q)) (hτ : ∀ q, o'.future q (-gradient J h τ q))
    (hΦ : IsometryOn I J g h U Φ) (hp : p ∈ U)
    (hf : ∀ v, o.future p v → o'.future (Φ p) (mfderiv I J Φ p v)) :
    1 ≤ value I J g h t τ Φ p := by
  have hs : Bel.FutureUnit o' (mfderiv I J Φ p (normal I g t p)) :=
    ⟨hf _ (normal_future_oriented o htime ht p),
      (hΦ.metric _ hp _ _).symm.trans (normal_unit (htime p))⟩
  exact (hs.comparison hh ⟨normal_future_oriented o' htime' hτ _,normal_unit (htime' _)⟩).1

end Curvature.Registration.Boost
