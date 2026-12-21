import Curvature.Registration.SmallGraph.Assembly
import Curvature.Registration.Reversal

/-!
# Comparing two segments in the same wave model

In `st:fd217-1:wave-hit`, the source and target are open in the original
developments. The maps preserve the initial labels and future normals in
both directions. The hit time and target label are chosen together with
one map that contains both closed normal segments.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Registration.WaveHit
open Harmonic (X)
open Scalar (Target)
open Einstein (point spacePart)
open SmallGraph (cylinder)

structure Model (G : Target → Chart.Form Target) (a : ℝ) : Prop where
  norm : ∀ y ∈ cylinder a 6, ‖G y‖ ≤ 8
  close : ∀ y ∈ cylinder a 6, ‖G y - G (point 0 (spacePart y))‖ ≤ 1/100
  row : ∀ y ∈ cylinder a 6, y 0 = 0 → ∀ w, G y (Sobolev.axis 0) w = -w 0
  symm : ∀ y ∈ cylinder a 6, ∀ v w, G y v w = G y w v
  axis : ∀ y ∈ cylinder a 6, G y (Sobolev.axis 0) (Sobolev.axis 0) < 0

variable {E E' H H' M M' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']

structure Match (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (g : BilinearField I M) (g' : BilinearField I' M') (t : M → ℝ) (t' : M' → ℝ)
    (ι : N → M) (ι' : N → M') (a : ℝ) (e : OpenPartialHomeomorph M M') : Prop where
  source : ∀ p ∈ e.source, t p < a
  target : ∀ q ∈ e.target, t' q < a
  isometry : IsometryOn I I' g g' e.source e
  inverse : IsometryOn I' I g' g e.target e.symm
  future : ∀ p ∈ e.source, ∀ v, Timelike g v ∧ 0 < mvfderiv I t p v ↔
    Timelike g' (mfderiv I I' e p v) ∧ 0 < mvfderiv I' t' (e p) (mfderiv I I' e p v)
  labels : ∀ x, ι x ∈ e.source → e (ι x) = ι' x
  normal : ∀ x, ι x ∈ e.source →
    mfderiv I I' e (ι x) (Curvature.normal I g t (ι x)) = Curvature.normal I' g' t' (ι' x)
  invLabels : ∀ x, ι' x ∈ e.target → e.symm (ι' x) = ι x
  invNormal : ∀ x, ι' x ∈ e.target →
    mfderiv I' I e.symm (ι' x) (Curvature.normal I' g' t' (ι' x)) = Curvature.normal I g t (ι x)

def Hit (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (g : BilinearField I M) (g' : BilinearField I' M') (t : M → ℝ) (t' : M' → ℝ)
    (ι : N → M) (ι' : N → M') (F : ℝ × N → M) (F' : ℝ × N → M')
    (a b s : ℝ) (x : N) : Prop :=
  ∃ r ∈ Ioo 0 b, ∃ y : N, ∃ e : OpenPartialHomeomorph M M',
    Match I I' g g' t t' ι ι' a e ∧
    (∀ v ∈ Icc 0 r, F (v,x) ∈ e.source) ∧ (∀ v ∈ Icc 0 s, F' (v,y) ∈ e.target) ∧
    e (F (r,x)) = F' (s,y)

variable {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {g : BilinearField I M} {g' : BilinearField I' M'} {t : M → ℝ} {t' : M' → ℝ}
    {ι : N → M} {ι' : N → M'} {F : ℝ × N → M} {F' : ℝ × N → M'}
    {a a' b s : ℝ} {x : N} {e : OpenPartialHomeomorph M M'}

theorem Match.mono (h : Match I I' g g' t t' ι ι' a e) (ha : a ≤ a') :
    Match I I' g g' t t' ι ι' a' e :=
  { h with source := fun p hp => (h.source p hp).trans_le ha
           target := fun q hq => (h.target q hq).trans_le ha }

theorem Hit.mono (h : Hit I I' g g' t t' ι ι' F F' a b s x) (ha : a ≤ a') :
    Hit I I' g g' t t' ι ι' F F' a' b s x := by
  obtain ⟨r,hr,y,e,he,h⟩ := h
  exact ⟨r,hr,y,e,he.mono ha,h⟩

end Curvature.Registration.WaveHit
