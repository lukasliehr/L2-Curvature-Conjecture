import Curvature.Heat.Parameter.Family
import Curvature.Optical.MassiveShear.Norms

/-!
# Larger constants for the slices and the heat blocks

For `st:fd115-2:massive`. The sharp prefix gives the slice bounds and the norm `ℬ⁰` at a constant
of its own, and the prepared family needs them at the constant dominating all rows. The slice
bounds are monotone in the constant. The heat operator of a leaf depends on its metric and frame
only: its resolvent is strongly measurable in a parameter for leaves with varying constants, and on
two points with the trivial σ-algebra this means that it is constant.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Massive

open Heat (Profiles)
open Heat.Parameter (Lists Time op)
open Sharp (X)
open Sharp.Frame (Leaf ListSpace)

/-- The heat operators of two leaves with the same metric and frame agree, whatever the comparison
constants of the leaves are. -/
theorem heat_operator_congr {K K' : ℝ} {M M' : ℝ≥0∞} (L : Leaf K M) (L' : Leaf K' M')
    (hg : L.P.g = L'.P.g) (he : L.e = L'.e) {r : ℕ} (φ : Heat.Symbol) (u : Lists r) :
    op L r φ u = op L' r φ u := by
  letI : TopologicalSpace Bool := ⊤
  letI : MeasurableSpace Bool := ⊥
  haveI : OpensMeasurableSpace Bool := ⟨MeasurableSpace.generateFrom_le fun s hs => by
    rcases (TopologicalSpace.isOpen_top_iff s).mp hs with rfl | rfl
    · exact MeasurableSet.empty
    · exact MeasurableSet.univ⟩
  haveI : SecondCountableTopology Bool := inferInstance
  let A (b : Bool) : Leaf (cond b K K') (cond b M M') := match b with
    | true => L
    | false => L'
  have h₁ (b : Bool) : (A b).P.g = L.P.g := by cases b <;> [exact hg.symm; rfl]
  have h₂ (b : Bool) : (A b).e = L.e := by cases b <;> [exact he.symm; rfl]
  have hA : Heat.Parameter.Joint A := by
    refine ⟨?_,?_,fun i => ?_,fun i => ?_⟩ <;> simp only [h₁,h₂]
    · exact L.P.smooth.continuous.comp continuous_snd
    · exact (L.P.smooth.continuous_fderiv (by simp)).comp continuous_snd
    · exact (L.smooth i).continuous.comp continuous_snd
    · exact ((L.smooth i).continuous_fderiv (by simp)).comp continuous_snd
  obtain ⟨c,hc⟩ := stronglyMeasurable_bot_iff.mp
    (hA.calculus φ (u := fun _ => u) stronglyMeasurable_const).1
  exact (congrFun hc true).trans (congrFun hc false).symm

/-- The slice bounds hold with every larger constant. -/
theorem Plane.Bounds.enlarge {P : Plane} {K K' h η : ℝ} (H : P.Bounds K h η) (hK : K ≤ K') :
    P.Bounds K' h η where
  one := H.one.trans hK
  ray := H.ray
  size := H.size
  close := H.close.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hK (add_nonneg H.ray.1 H.size.1)))
  derivative := H.derivative.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hK H.size.1))

/-- The heat norms of two families with the same metrics and frames agree, whatever the constants
and the sizes of the families are. -/
theorem Family.Y_congr {K K' h h' η η' s : ℝ} (F : Family K h η s) (F' : Family K' h' η' s)
    (hg : ∀ t, (F.slice t).g = (F'.slice t).g) (he : ∀ t, (F.slice t).e = (F'.slice t).e)
    (p : Profiles) (q : Mode) {r : ℕ} (f : Time s × X → ListSpace r) : F.Y p q f = F'.Y p q f := by
  have h₁ (u : Time s → Lists r) (j : ℕ) (t : Time s) : F.block p u j t = F'.block p u j t :=
    heat_operator_congr _ _ (hg t) (he t) _ _
  have h₂ (t : Time s) : (F.leaf t).P.μ = (F'.leaf t).P.μ := by
    change volume.withDensity _ = volume.withDensity _
    refine congrArg _ (funext fun x => ?_)
    change ENNReal.ofReal √(Matrix.det _) = ENNReal.ofReal √(Matrix.det _)
    exact congrArg (fun g : X → Chart.Form X => ENNReal.ofReal √(Matrix.of fun i j : Fin 2 =>
      g x (Sobolev.axis i) (Sobolev.axis j)).det) (hg t)
  have h₃ {K h η : ℝ} (F : Family K h η s) (u : Time s → Lists r) (j : ℕ) (t : Time s) :
      ‖F.areaBlock p u j t‖ₑ = eLpNorm (F.block p u j t) 2 (F.leaf t).P.μ :=
    (Lp.enorm_def _).trans (eLpNorm_congr_ae (EventuallyEq.symm
      ((withDensity_absolutelyContinuous _ _).ae_le (F.block_ae p u j t))))
  have h₄ (u : Time s → Lists r) : F.Yq p q u = F'.Yq p q u := by
    cases q with
    | two => simp only [Family.Yq,h₁]
    | sup => simp only [Family.Yq,h₃,h₁,h₂]
  simp only [Family.Y,h₄]

end Curvature.Optical.Massive

namespace Curvature.Optical.MassiveShear.Face

open Angular (Sphere Space)
open Massive (atTime)

variable {S : ℝ} {G : Geometry S} {v : ℝ} {θ : Sphere} (F : Face G v θ)

/-- The norm `ℬ⁰` on a face does not depend on the constants of the slice bounds. -/
theorem besov_congr {K K' h h' η η' : ℝ} (hs : ∀ t, (atTime F.setting t).Bounds K h η)
    (hc : h + η ≤ (2*K)⁻¹) (hs' : ∀ t, (atTime F.setting t).Bounds K' h' η')
    (hc' : h' + η' ≤ (2*K')⁻¹) (prof : Heat.Profiles) {r : ℕ}
    (T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ) : F.besov hs hc prof T = F.besov hs' hc' prof T :=
  (F.family hs hc).Y_congr (F.family hs' hc') (fun _ => rfl) (fun _ => rfl) prof .sup (F.list T)

end Curvature.Optical.MassiveShear.Face
