import Curvature.Initial.ForcedStrip.Levels.Normal
import Curvature.Geometry.LocalInverse

/-!
# The horizontal chart on the metric level

For Lemma 49.10 (`st:fe062-1:strip-level`), use the local coordinates
given by the regular phase extension and the two horizontal labels.
The inverse on the level is the original graph as a germ. In particular
the metric and all of its derivatives on the level are intrinsic to
the prescribed graph, even at the boundary.
-/

open Filter Module Set IsManifold Manifold Matrix
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Levels
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane horizontal)
open RicciCoordinates (field form)
open LocalLevels (Data level)
open Atlas

local notation "I" => 𝓘(ℝ,Ambient)
local notation "P" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {F : Phase} {g : Field} {w : Sphere}
    {x : Ambient} {U : Set Ambient} {u : Ambient → ℝ} {s : ℝ}

namespace Extension
variable (E : Extension F g w U u) (h : S2 F)
include E h

theorem adapted (hx : x ∈ U) (hs : x ∈ F.S w) :
    ∃ A : Coarea.AdaptedChart U u E.data.split, x ∈ A.chart.source ∧
      ∀ y, (E.data.split (A.chart y)).2 = F.foot w y := by
  let L := E.data.split
  let K := horizontal ∘L euclideanOperator (F.Q w)ᵀ
  let B : Ambient → Ambient := fun y => L.symm (u y,K y)
  have hu := contMDiffOn_iff_contDiffOn.mp E.data.smooth
  have hb : ContDiffOn ℝ ∞ B U :=
    L.symm.contDiff.comp_contDiffOn (hu.prodMk K.contDiff.contDiffOn)
  have hd := ((hu.contDiffAt (E.data.open_set.mem_nhds hx)).differentiableAt (by simp))
  have he : fderiv ℝ u x = F.du w x :=
    derivative_eq E.data.open_set hx hs hd E.agrees
  have hi : Function.Injective (fderiv ℝ B x) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro v hv
    have hr : HasFDerivAt B _ x :=
      L.symm.toContinuousLinearMap.hasFDerivAt.comp x (hd.hasFDerivAt.prodMk K.hasFDerivAt)
    rw [hr.fderiv,he] at hv
    have hz : (F.du w x v,K v) = 0 := L.symm.injective (hv.trans (map_zero L.symm).symm)
    have h₁ : F.du w x v = 0 := congrArg Prod.fst hz
    have h₂ : F.foot w v = 0 := congrArg Prod.snd hz
    exact (F.push_foot w h hs v h₁).symm.trans (by rw [h₂,map_zero])
  obtain ⟨χ,hχ,hxχ,hsub,hc,hd'⟩ :=
    smoothLocalInverse_of_injective E.data.open_set hx hb (by simp) hi
  have hc' : χ ∈ maximalAtlas I ∞ Ambient :=
    (mem_maximalAtlas_iff_contMDiffOn _).mpr ⟨hc.contMDiffOn,hd'.contMDiffOn⟩
  have hy (y) : E.data.split (χ y) = (u y,F.foot w y) := by
    rw [hχ]
    exact L.apply_symm_apply _
  exact ⟨⟨χ,hc',hsub,fun y _ => congrArg Prod.fst (hy y)⟩,hxχ,
    fun y => congrArg Prod.snd (hy y)⟩

theorem leaf_chart (p : level U u s) (hs : p.val ∈ F.S w) :
    letI := (E.data.embedded s).charted
    ∃ χ : OpenPartialHomeomorph (level U u s) Plane,
      χ ∈ maximalAtlas P ∞ (level U u s) ∧ p ∈ χ.source ∧ χ p = F.foot w p.val ∧
      (fun y => (χ.symm y).val) =ᶠ[𝓝 (χ p)] (fun y => F.X w (s,y)) := by
  letI := (E.data.embedded s).charted
  obtain ⟨A,hp,hfoot⟩ := E.adapted h p.property.1 hs
  let χ := (A.slice s).coordinates p
  have hc (z : level U u s) : χ z = F.foot w z.val := hfoot z.val
  have hu : F.u (p.val,w) = s := (E.agrees ⟨p.property.1,hs⟩).symm.trans p.property.2
  have ht : s ∈ Continuity.times 2 := hu ▸ (F.labels_mem w hs).1
  have he : F.X w (s,χ p) = p.val := by
    rw [hc]
    exact (congrArg (fun r => F.X w (r,F.foot w p.val)) hu.symm).trans (F.X_labels w hs)
  have hh : ∀ᶠ y in 𝓝 (χ p), F.X w (s,y) ∈ A.chart.source :=
    (F.chart w ht).1.continuous.continuousAt.preimage_mem_nhds
      (A.chart.open_source.mem_nhds (he.symm ▸ hp))
  refine ⟨χ,A.slice_atlas (E.data.embedded s) p,hp,hc p,?_⟩
  filter_upwards [χ.open_target.mem_nhds (χ.map_source hp),hh] with y hy hy'
  have hz : (χ.symm y).val ∈ A.chart.source := χ.map_target hy
  apply A.chart.injOn hz hy'
  apply E.data.split.injective
  apply Prod.ext
  · rw [A.coordinates _ hz,A.coordinates _ hy',(χ.symm y).property.2,
      E.agrees ⟨A.subset hy',F.mem w ⟨ht,trivial⟩⟩]
    exact (F.u_X w (z := (s,y)) ⟨ht,trivial⟩).symm
  · rw [hfoot,hfoot,← hc,χ.right_inv hy,F.foot_X]

end Extension

variable (D : Data (Local.ambient g) U u)
    {χ : OpenPartialHomeomorph (level U u s) Plane}
    (hχ : letI := (D.embedded s).charted
      χ ∈ maximalAtlas P ∞ (level U u s))
    {p : level U u s} (hp : p ∈ χ.source)
    (hi : (fun y => (χ.symm y).val) =ᶠ[𝓝 (χ p)] (fun y => F.X w (s,y)))

include hχ hp hi

theorem leaf_vectors (v : Plane) :
    letI := (D.embedded s).charted
    D.incl s p ((differential hχ hp).symm v) = F.push w s (χ p) v := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  have ha : OpenPartialHomeomorph.refl Ambient ∈ maximalAtlas I ∞ Ambient :=
    chart_mem_maximalAtlas p.val
  have hd := coordinate_deriv hχ hp ha (f := Subtype.val) (by trivial)
    ((D.embedded s).inclusion_smooth.mdifferentiable (by simp) p) v
  rw [differential_refl] at hd
  exact hd.symm.trans (DFunLike.congr_fun (hi.fderiv_eq (𝕜 := ℝ)) v)

theorem coefficients_eq (hs : s ∈ Continuity.times 2) :
    letI := (D.embedded s).charted
    coefficients χ (D.gamma s) =ᶠ[𝓝 (χ p)] field (F.gamma g w s) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  filter_upwards [χ.open_target.mem_nhds (χ.map_source hp),hi.eventuallyEq_nhds]
    with y hy hy'
  obtain ⟨q,hq,rfl⟩ := χ.surjOn hy
  have he : F.X w (s,χ q) = q.val :=
    hy'.eq_of_nhds.symm.trans (congrArg Subtype.val (χ.left_inv hq))
  ext v z
  rw [coefficients_apply hχ hq,LocalLevels.Data.gamma,D.restrict_apply,
    leaf_vectors D hχ hq hy',leaf_vectors D hχ hq hy']
  exact Eq.trans (by rw [he]; rfl) (F.push_pair w g hs (χ q) v z)

omit hχ hp hi in
theorem christoffel_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → Chart.Form E} {y : E} (he : a =ᶠ[𝓝 y] b) :
    Chart.christoffel a y = Chart.christoffel b y := by
  rw [Chart.christoffel,Chart.christoffel,he.eq_of_nhds,he.fderiv_eq]

theorem connection_eq (hs : s ∈ Continuity.times 2) :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    ∀ X Y : TangentField Plane (level U u s), MDifferentiableAt P (P).tangent (T% Y) p →
      vectorCoords χ ((D.riemannian s).toSmoothMetric.cov X Y) (χ p) =
        F.D g w s (vectorCoords χ X) (vectorCoords χ Y) (χ p) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  intro X Y hy
  rw [(D.riemannian s).toSmoothMetric.cov_inChart hχ hp hy X,Chart.vectorDeriv,
    christoffel_eq (coefficients_eq D hχ hp hi hs)]
  rfl

end Curvature.Initial.ForcedStrip.Levels
