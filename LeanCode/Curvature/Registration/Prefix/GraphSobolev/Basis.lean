import Curvature.Registration.Family.Energy.Input
import Curvature.ScalarRegion.MetricNorm.Basic

/-!
# Graph gradients in an orthonormal triple

Lemma 130.14 (jet:trace). The sum of the gradient lengths of all
components is the sum of the three directional squares of the
array. Each derivative differentiates the whole graph map.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Model)
open Extension.Classical (Choices Setup)
open ScalarRegion (arrayLength)
open Family.Energy (graphForm)
local notation "L" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)

namespace GraphSobolev

theorem form_square {G : Chart.Form X} {b : Basis (Fin 3) ℝ X}
    (hb : ∀ i j, G (b i) (b j) = if i = j then 1 else 0)
    (hi : G.IsInvertible) (D : X →L[ℝ] ℝ) :
    G (G.inverse D) (G.inverse D) = ∑ i, D (b i) ^ 2 := by
  let v := G.inverse D
  have he : G v = D := hi.self_apply_inverse _
  have hv (i : Fin 3) : b.repr v i = D (b i) := by
    have h := congrArg (fun w => G w (b i)) (b.sum_repr v)
    simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul,hb,he] at h
    simpa using h
  change G v v = _
  rw [he,← b.sum_repr v,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,hv,smul_eq_mul,sq]

end GraphSobolev

namespace Family.Base
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A) {ι : Type*} [Fintype ι] (z : ι → I.cap.R.M → ℝ)
    {x : X}

theorem graph_symm (hx : x ∈ I.cut.B) (u v : X) :
    graphForm I.cut x u v = graphForm I.cut x v u :=
  I.cut.symm (I.cut.graph_sub hx) _ _

theorem graph_comparable (hx : x ∈ I.cut.B) :
    SpatialCap.Comparable F.Λ (graphForm I.cut x) :=
  I.G.comparison x (ball_subset_ball F.outer.le hx)

theorem graph_continuous : ContinuousOn (graphForm I.cut) I.cut.B := by
  suffices hs : ContDiffOn ℝ ∞ (graphForm I.cut) I.cut.B from hs.continuousOn
  have hg := I.cut.smoothg.smoothOn.comp (I.cut.smoothh.prodMk contDiffOn_id)
    I.cut.graph_sub
  have hd := I.cut.smoothh.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)
  have hc (v : X) : ContDiffOn ℝ ∞
      (fun x => ScalarRegion.column (fderiv ℝ I.cut.h x) v) I.cut.B :=
    (hd.clm_apply contDiffOn_const).prodMk contDiffOn_const
  apply (Atlas.smooth_entries_iff (finBasis ℝ X)).mp
  intro i j
  exact (hg.clm_apply (hc _)).clm_apply (hc _)

theorem graph_gradient_sq (hx : x ∈ I.cut.B) :
    ∃ b : Basis (Fin 3) ℝ X,
      (∀ i j, graphForm I.cut x (b i) (b j) = if i=j then 1 else 0) ∧
      (∑ m, graphForm I.cut x (I.graphGrad z m x) (I.graphGrad z m x)) =
        ∑ i, ∑ m, fderiv ℝ (z m ∘ I.graphPoint) x (b i)^2 := by
  obtain ⟨b,hb⟩ := exists_ortho_frame (B := (graphForm I.cut x).toBilinForm)
    (I.graph_symm hx) (fun _ hv => Energy.graphForm_pos hx hv) (show finrank ℝ X = 3 by simp [X])
  refine ⟨b,hb,?_⟩
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i m =>
    fderiv ℝ (z m ∘ I.graphPoint) x (b i)^2)]
  exact Finset.sum_congr rfl fun m _ => GraphSobolev.form_square
    (G := graphForm I.cut x) (b := b) hb (Energy.graphForm_invertible hx)
      (fderiv ℝ (z m ∘ I.graphPoint) x)

theorem graph_volume_eq :
    (ScalarRegion.MetricNorm.measure (graphForm I.cut)).restrict I.cut.B = I.cut.graphVolume := by
  rw [ScalarRegion.MetricNorm.measure,restrict_withDensity isOpen_ball.measurableSet]
  rfl

theorem graph_sobolev_ae : ∀ᵐ x ∂I.cut.graphVolume, x ∈ I.cut.B :=
  (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (μ := volume) isOpen_ball.measurableSet)

end Family.Base
end Curvature.Registration
