import Curvature.Introduction.Propagation.Local.Reduction
import Curvature.Introduction.Propagation.Graph

/-!
# Local observer finiteness at a single order

Lemma 1.27 (`st:fe001-1:local`). The truncated metric is fixed
before all the lattice centres. Each chart integral is estimated in
the original forward leaf by the observer bound, with reversal used
only in obtaining its graph and matching at the initial slice.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Propagation
open Harmonic (X)
open Temporal (Leaf)
local notation "S" => 𝓘(ℝ,X)
local notation "L" => 𝓡∂ 4
local notation "E₄" => 𝓡 4
open Registration
open Einstein (point)
open Einstein.EndWaves (Wave)

namespace Control

variable {D : MaximalData} {m : ℕ} (Q : Control D m)
    {T A : ℝ} (P : CutDevelopment D T)

theorem tests (hA : 0 ≤ A) (ht : T ≤ Q.duration A)
    (hn : ∀ p : P.Y, lapse L P.g P.t p ≤ 1)
    (ha : ∀ p : P.Y, √(P.g p (P.dev.normalAcceleration p) (P.dev.normalAcceleration p)) ≤ A) :
    P.dev.patchTest Q.chart Q.r Q.a Q.δ Q.B Q.ε m := by
  intro u j _ N _ G hG n hn'
  have hc := mem_centers.mp hn'
  have hr : ‖center n‖+8 < (N:ℝ)+12 := by linarith [hc.2]
  obtain ⟨x,H⟩ := translated_match D Q.chart Q.time Q.buffer Q.comparable hG
    (center n) hc.1 hr
  obtain ⟨Y,U,e,k,ho,hy,_,hi,hm,he,het,hs,hk,hw,hl⟩ :=
    graph_patch P.dev P.clock P.carrier hA Q.coeff Q.small.1 ht hn ha H u
  have hsub : ball (0:X) 2 ⊆ e.target := by rw [het]; exact ball_subset_ball (by norm_num)
  have heq : patch Q.chart.y Q.chart.y.source n ⊆
      (EndModel.label Q.chart.y (center n)).source ∩
        (EndModel.label Q.chart.y (center n)) ⁻¹' ball 0 1 := by
    intro y h
    have hh : Q.chart.y y - center n ∈ ball (0:X) 1 :=
      mem_ball_zero_iff.mpr (by rw [← dist_eq_norm]; exact mem_ball.mp h.2)
    exact ⟨⟨⟨h.1,trivial⟩,ball_subset_ball (by norm_num : (1:ℝ) ≤ 5) hh⟩,hh⟩
  have hs₀ : ContDiffOn ℝ ∞ k e.target := het.symm ▸ hk.smooth
  have hh (y) (h : y ∈ e.target) := (hw y (het.le h)).1
  have hb (y) (h : y ∈ ball (0:X) 2) :
      ‖fderiv ℝ k y‖ ≤ 1 ∧
      ‖mvfderiv L Y (e.symm y).val (normal L P.g P.t (e.symm y).val)‖ ≤ 2 ∧
      ‖EndModel.translate (center n) G (Y (e.symm y).val)‖ ≤ 8 ∧
      ‖(EndModel.translate (center n) G (Y (e.symm y).val)).inverse‖ ≤ 8 := by
    have hm' := hi (hs (e.map_target (hsub h)))
    have hh' := het.le (hsub h)
    exact ⟨(hk.slope _ hh').trans Q.small.2,(hw _ hh').2,H.toCylinder.model.norm _ hm',
      H.toCylinder.inverse _ hm'⟩
  have hg := P.dev.space.graph_observer_on u he measurableSet_ball hsub ho hs
    hy.contMDiffOn H.toCylinder.regular hi hm hs₀ hh hb j
  refine ⟨k,hk,(lintegral_mono_set ((image_mono heq).trans hl)).trans
    (hg.trans_eq (congrArg (ENNReal.ofReal (64^(j+5)) * ·) ?_))⟩
  exact graph_integral_translate (Einstein.metric G) j (center n) k 2

end Control
end Curvature.Propagation

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf)
open Propagation
local notation "S" => 𝓘(ℝ,X)
universe u v w z

variable {E : Type v} {H : Type w} {Y : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace Y] [ChartedSpace H Y]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ Y]
    [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I Y}
    {t : Y → ℝ} {ι : D.M → Y} {F : ℝ × D.M → Y}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

theorem local_observer_finite (hd : d.Smooth) (ha : d.Admissible)
    (he : D.AsymptoticallyFlat) {m : ℕ} (hm : 1 ≤ m) (hP : D.P m < ⊤)
    {b : J} (hb : 0 < b.val) {C : ℝ} (hc : 1 ≤ C)
    (hlow : ∀ s : J, s ≤ b → d.H s 0 ≤ ENNReal.ofReal C ∧ ENNReal.ofReal C⁻¹ ≤ d.radius s) :
    ∃ T ∈ Ioc (0:ℝ) b.val, (⨆ s : J, ⨆ _ : s.val ∈ Icc 0 T, d.H s m) < ⊤ := by
  obtain ⟨Q⟩ := Control.exists_control he hm hP
  exact d.finite_from_patches hd ha he hb hc hlow Q fun P => Q.tests P

end Curvature.Development
