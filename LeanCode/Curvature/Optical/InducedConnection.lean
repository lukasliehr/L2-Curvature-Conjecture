import Curvature.Optical.InducedConnection.Inclusion

/-!
# Induced connections and covariant slots

Part 10, `st:fm102-1:induced-connection`. The manifold identities are
`vector` and `tensor`. The ambient model may have boundary. As in the
vector derivative we differentiate within the actual chart target.
The covariant slot formula works with either real or complex values.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Optical.InducedConnection

variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N] {j : M → N} {p : M} {r : ℕ}

abbrev Field (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    (r : ℕ) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :=
  ∀ p : M, ContinuousMultilinearMap ℝ (fun _ : Fin r => TangentSpace I p) W

def restriction (I : ModelWithCorners ℝ E H) (j : M → N) (A : Field J N r W) :
    Field I M r W := fun q =>
  (A (j q)).compContinuousLinearMap (fun _ => mfderiv I J j q)

def entry (A : Field I M r W) (a : M) (y : E) : E [×r]→L[ℝ] W :=
  let q := (extChartAt I a).symm y
  (A q).compContinuousLinearMap (fun _ => (chartD I a q).inverse)

theorem entry_apply [IsManifold I 1 M] (A : Field I M r W) {a q : M}
    (hq : q ∈ (extChartAt I a).source) (v : Fin r → TangentSpace I q) :
    entry A a (extChartAt I a q) (fun i => chartD I a q (v i)) = A q v := by
  unfold entry
  rw [(extChartAt I a).left_inv hq]
  change A q (fun i => (chartD I a q).inverse (chartD I a q (v i))) = A q v
  simp only [(chartD_invertible I hq).inverse_apply_self]

variable [IsManifold I ∞ M] [IsManifold J ∞ N]

theorem restriction_entry {f : E → F} {D : Set E} (R : ChartRepresentative I J j p (j p) p f D)
    (hD : D ⊆ (extChartAt I p).target) (hj : ContMDiff I J ∞ j) (A : Field J N r W) :
    entry (restriction I j A) p =ᶠ[𝓝 (extChartAt I p p)] pull f (entry A (j p)) := by
  filter_upwards [R.isOpen.mem_nhds R.mem] with y hy
  obtain ⟨q, hq, rfl⟩ := (extChartAt I p).surjOn (hD hy)
  ext v
  let w := fun i => (chartD I p q).inverse (v i)
  have hv : v = fun i => chartD I p q (w i) :=
    funext fun _ => ((chartD_invertible I hq).self_apply_inverse _).symm
  rw [hv, entry_apply _ hq, pull_apply, R.agrees _ hq hy]
  simp_rw [R.deriv hq hy ((hj q).mdifferentiableAt (by simp))]
  rw [entry_apply A (R.mapsTo _ hq hy)]
  rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {h : BilinearField J N} {g : BilinearField I M}

/-- Covariant differentiation by the slot rule in the same preferred
chart as the Levi-Civita connection. -/
def derivative (hg : SmoothMetric I g) (A : Field I M r W) (p : M)
    (u : TangentSpace I p) (v : Fin r → TangentSpace I p) : W :=
  slots (hg.representative p) (entry A p) (extChartAt I p).target
    (extChartAt I p p) (chartD I p p u) (fun i => chartD I p p (v i))

omit [FiniteDimensional ℝ E] in
theorem normal_entry {f : E → F} {D : Set E} (R : ChartRepresentative I J j p (j p) p f D)
    (hh : SmoothMetric J h) (hj : ContMDiff I J ∞ j) (A : Field J N r W)
    (hn : ∀ (i : Fin r) (v : Fin r → TangentSpace J (j p)),
      (∀ w, h (j p) (v i) (mfderiv I J j p w) = 0) → A (j p) v = 0) :
    KillsNormals (fderiv ℝ f (extChartAt I p p)) (hh.representative (j p) (f (extChartAt I p p)))
      (entry A (j p) (f (extChartAt I p p))) := by
  obtain ⟨_, B⟩ := hh.representative_spec (j p)
  have hp := mem_extChartAt_source (I := I) p
  rw [R.agrees _ hp R.mem]
  intro i v hv
  let w := fun i => (chartD J (j p) (j p)).inverse (v i)
  have he : v = fun i => chartD J (j p) (j p) (w i) :=
    funext fun _ => ((chartD_invertible J B.source).self_apply_inverse _).symm
  rw [he, entry_apply A B.source]
  apply hn i
  intro u
  have hu := hv (chartD I p p u)
  rw [he, R.deriv hp R.mem ((hj p).mdifferentiableAt (by simp)), B.eval B.source B.mem] at hu
  exact hu

/-- Restriction commutes with the covariant derivative evaluated in
tangent slots if the ambient tensor kills every normal input. A single
point of differentiability and vanishing suffices. -/
theorem tensor [I.Boundaryless] (hg : SmoothMetric I (inducedField I J j h))
    (hh : SmoothMetric J h) (hj : ContMDiff I J ∞ j) (A : Field J N r W)
    (hA : DifferentiableWithinAt ℝ (entry A (j p)) (extChartAt J (j p)).target
      (extChartAt J (j p) (j p)))
    (hn : ∀ (i : Fin r) (v : Fin r → TangentSpace J (j p)),
      (∀ w, h (j p) (v i) (mfderiv I J j p w) = 0) → A (j p) v = 0)
    (u : TangentSpace I p) (v : Fin r → TangentSpace I p) :
    derivative hg (restriction I j A) p u v =
      derivative hh A (j p) (mfderiv I J j p u) (fun i => mfderiv I J j p (v i)) := by
  obtain ⟨f, D, _, R, hD, P⟩ := chart hg hh hj p
  have hp := mem_extChartAt_source (I := I) p
  have hd : DifferentiableWithinAt ℝ (entry A (j p)) (extChartAt J (j p)).target
      (f (extChartAt I p p)) := by rwa [R.agrees _ hp R.mem]
  have H := P.tensor R.mem (side R hD) hd (normal_entry R hh hj A hn)
    (chartD I p p u) (fun i => chartD I p p (v i))
  simp_rw [R.deriv hp R.mem ((hj p).mdifferentiableAt (by simp)), R.agrees _ hp R.mem] at H
  have he := restriction_entry R hD hj A
  unfold derivative
  rw [← H, slots, slots, fderivWithin_univ,
    fderivWithin_of_isOpen (isOpen_extChartAt_target p) (mem_extChartAt_target p),
    he.fderiv_eq (𝕜 := ℝ), he.eq_of_nhds]

end Curvature.Optical.InducedConnection
