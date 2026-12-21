import Curvature.Initial.PrefixLevels.Chart

/-!
# The metric and curvature in the horizontal coordinates

Lemma 53.15 (`st:fe067-1:prefix-levels`).
The derivative of the inverse chart on the two coordinate axes
is the ordered pair of graph tangents.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PrefixLevels
open Parabolic.Graph (Field Ambient Label Plane Φ strip phase)
open Sobolev (axis sum_coord_axis)
open Atlas

local notation "I" => 𝓘(ℝ,Ambient)
local notation "P" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false

variable {J : Set ℝ} {f : Label → ℝ} {g : Field} {s : ℝ} (h : Parabolic.Graph.Rising J f)
  (hs : s ∈ J) {O : Set Ambient} {u : Ambient → ℝ}
  (D : LocalLevels.Data (Local.ambient g) O u)
  (χ : OpenPartialHomeomorph (LocalLevels.level O u s) Plane)
  (ha : letI := (D.embedded s).charted
        χ ∈ maximalAtlas P ∞ (LocalLevels.level O u s))
  (ht : χ.target = univ)
  (hi : ∀ y, (χ.symm y).val = Φ f (s,y))

include h hs hi in
theorem leaf_vectors (x : LocalLevels.level O u s) (hx : x ∈ χ.source) (i : Fin 2) :
    letI := (D.embedded s).charted
    D.incl s x ((differential ha hx).symm (axis i)) =
      Parabolic.Graph.X (Parabolic.Graph.slope f (s,χ x)) i := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  have ha' : OpenPartialHomeomorph.refl Ambient ∈ maximalAtlas I ∞ Ambient :=
    chart_mem_maximalAtlas x.val
  have hd := coordinate_deriv ha hx ha' (f := Subtype.val) (by trivial)
    ((D.embedded s).inclusion_smooth.mdifferentiable (by simp) x) (axis i)
  have he : (OpenPartialHomeomorph.refl Ambient) ∘
      (Subtype.val : LocalLevels.level O u s → Ambient) ∘ χ.symm =
      fun y => Φ f (s,y) := funext hi
  rw [he] at hd
  have hh (v : TangentSpace I x.val) : differential ha' (show x.val ∈
      (OpenPartialHomeomorph.refl Ambient).source from trivial) v = (v : Ambient) := by
    change mfderiv I I (id : Ambient → Ambient) x.val v = _
    rw [mfderiv_id]
    rfl
  rw [hh] at hd
  refine hd.symm.trans ?_
  exact ((((h.spatial.contDiff_graph hs).differentiable one_ne_zero _).hasFDerivAt.hasLineDerivAt
    (axis i)).unique (h.spatial.graph_derivative hs (χ x) i))

include h hs ha ht hi in
theorem coefficients_eq :
    letI := (D.embedded s).charted
    coefficients χ (D.gamma s) = fun y => RicciCoordinates.form
      (Parabolic.Graph.metric g f (s,y)) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  funext y
  obtain ⟨x,hx,rfl⟩ := χ.surjOn (show y ∈ χ.target by rw [ht]; trivial)
  have hx' : Φ f (s,χ x) = x.val := (hi _).symm.trans (congrArg Subtype.val (χ.left_inv hx))
  have he (i j : Fin 2) : coefficients χ (D.gamma s) (χ x) (axis i) (axis j) =
      RicciCoordinates.form (Parabolic.Graph.metric g f (s,χ x)) (axis i) (axis j) := by
    have hf : RicciCoordinates.form (Parabolic.Graph.metric g f (s,χ x)) (axis i) (axis j) =
        (Parabolic.Graph.metric g f (s,χ x)) i j := RicciCoordinates.form_axis _ i j
    rw [hf,coefficients_apply ha hx,LocalLevels.Data.gamma,D.restrict_apply,
      leaf_vectors h hs D χ ha hi,leaf_vectors h hs D χ ha hi,
      Parabolic.Graph.metric,Parabolic.Graph.gamma,
      Matrix.of_apply,hx']
    rfl
  ext v w
  rw [← sum_coord_axis v,← sum_coord_axis w]
  simp only [map_sum,map_smul,sum_apply,smul_apply,he]

include h hs ha ht hi in
theorem gauss_eq (x : LocalLevels.level O u s) (hx : x ∈ χ.source) :
    D.gaussCurvature s x = Continuity.gauss g f (s,χ x) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  rw [LocalLevels.Data.gaussCurvature,
    (Hypersurface.traces_inChart (D.riemannian s).toSmoothMetric ha hx).2,
    coefficients_eq h hs D χ ha ht hi,Continuity.gauss]
  ring

end Curvature.Initial.PrefixLevels
