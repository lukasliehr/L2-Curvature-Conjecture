import Curvature.Initial.ForcedStrip.Levels.Chart

/-!
# Tangential connection up to the strip boundary

Lemma 49.10 (`st:fe062-1:strip-level`), part (b). A vector field
only has to be tangent along the chosen leaf. Along that leaf
the differential of the horizontal chart identifies the intrinsic
covariant derivative, and the normal correction is the second form.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (field form)
open LocalLevels (Data level)
open Atlas

local notation "I" => 𝓘(ℝ,Ambient)
local notation "P" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {x : Ambient} {U : Set Ambient} {u : Ambient → ℝ} {s : ℝ} {V : Ambient → Ambient}

namespace Levels

theorem section_smooth (ho : IsOpen U) (hv : ContDiffOn ℝ ∞ V U) :
    SmoothOn (fun y => (V y : TangentSpace I y)) U := by
  intro y hy
  exact (contMDiffAt_vectorSpace_iff_contDiffAt.mpr
    (hv.contDiffAt (ho.mem_nhds hy))).contMDiffWithinAt

variable (D : Data (Local.ambient g) U u)
    {χ : OpenPartialHomeomorph (level U u s) Plane}
    (hχ : letI := (D.embedded s).charted
      χ ∈ maximalAtlas P ∞ (level U u s))
    {p : level U u s} (hp : p ∈ χ.source)
    (hi : (fun y => (χ.symm y).val) =ᶠ[𝓝 (χ p)] (fun y => F.X w (s,y)))

include hχ hp hi

theorem incl_eq :
    letI := (D.embedded s).charted
    ∀ v : TangentSpace P p, D.incl s p v = F.push w s (χ p) (differential hχ hp v) := by
  letI := (D.embedded s).charted
  intro v
  rw [← leaf_vectors D hχ hp hi,ContinuousLinearEquiv.symm_apply_apply]

theorem tangent_field {W : Plane → Plane} (hW : ContDiffAt ℝ ∞ W (χ p))
    (hv : ∀ᶠ y in 𝓝 (χ p), F.push w s y (W y) = V (F.X w (s,y))) :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    ∃ Y : TangentField Plane (level U u s), ContMDiffAt P (P).tangent ∞ (T% Y) p ∧
      vectorCoords χ Y =ᶠ[𝓝 (χ p)] W ∧ ∀ᶠ q in 𝓝 p, D.incl s q (Y q) = V q.val := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  let Y : TangentField Plane (level U u s) :=
    fun q => (mfderiv P P χ q).inverse (W (χ q))
  have hl (q : level U u s) (hq : q ∈ χ.source) :
      differential hχ hq (Y q) = W (χ q) :=
    (show (mfderiv P P χ q).IsInvertible from ⟨differential hχ hq,rfl⟩).self_apply_inverse _
  have he : vectorCoords χ Y =ᶠ[𝓝 (χ p)] W := by
    filter_upwards [χ.open_target.mem_nhds (χ.map_source hp)] with y hy
    obtain ⟨q,hq,rfl⟩ := χ.surjOn hy
    rw [vectorCoords_apply hχ hq,hl]
  refine ⟨Y,(vectorCoords_regularAt_iff hχ hp (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).mp
    (hW.congr_of_eventuallyEq he),he,?_⟩
  have hc := (χ.continuousAt hp).tendsto
  filter_upwards [χ.open_source.mem_nhds hp,hc.eventually hi.eventuallyEq_nhds,
    hc.eventually hv] with q hq hq' hq''
  rw [incl_eq D hχ hq hq',hl,hq'']
  exact congrArg V (hq'.eq_of_nhds.symm.trans (congrArg Subtype.val (χ.left_inv hq)))

theorem derivative_eq_push (hs : s ∈ Continuity.times 2) {W : Plane → Plane}
    (hW : ContDiffAt ℝ ∞ W (χ p)) (hV : ContDiffOn ℝ ∞ V U)
    (hv : ∀ᶠ y in 𝓝 (χ p), F.push w s y (W y) = V (F.X w (s,y))) (a : Plane) :
    D.metric.vectorDerivative (fun q => (V q : TangentSpace I q)) p.val (F.push w s (χ p) a) =
      (show TangentSpace I p.val from F.push w s (χ p) (F.D g w s (fun _ => a) W (χ p))) -
        D.theta p.val (F.push w s (χ p) a) (V p.val) • LocalLevels.normal (Local.ambient g) u p.val := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  obtain ⟨Y,hY,he,hY'⟩ := tangent_field D hχ hp hi hW hv
  have hz := ((section_smooth D.open_set hV).contMDiffAt
    (D.open_set.mem_nhds p.property.1)).mdifferentiableAt (by simp)
  have ht := D.tangent_extension s p Y hY (fun q => (V q : TangentSpace I q))
    hz hY' ((differential hχ hp).symm a)
  have hd := (D.riemannian s).toSmoothMetric.vectorDerivative_inChart hχ hp
    (hY.mdifferentiableAt (by simp)) ((differential hχ hp).symm a)
  rw [ContinuousLinearEquiv.apply_symm_apply,← vectorCoords_apply hχ hp Y,
    he.fderiv_eq (𝕜 := ℝ),he.eq_of_nhds,christoffel_eq (coefficients_eq D hχ hp hi hs)] at hd
  rw [leaf_vectors D hχ hp hi,hY'.self_of_nhds,incl_eq D hχ hp hi,hd] at ht
  exact ht

namespace Extension

omit hχ hp hi in
theorem tangent_connection (E : Extension F g w U u) (h : S2 F)
    (p : level U u s) (hs : p.val ∈ F.S w)
    {Z : Ambient → Ambient} (hZ : ContDiffOn ℝ ∞ Z U) (he : EqOn Z V (U ∩ F.S w))
    (hv : ∀ y ∈ F.P w s, F.du w y (V y) = 0)
    {a : Ambient} (ha : F.du w p.val a = 0) :
    F.vectorD g w V p.val a = F.tangentD g w V p.val a -
      F.theta g w p.val a (V p.val) • F.N g w p.val := by
  letI := (E.data.embedded s).charted
  obtain ⟨χ,hχ,hp,hc,hi⟩ := E.leaf_chart h p hs
  have hu : F.u (p.val,w) = s := (E.agrees ⟨p.property.1,hs⟩).symm.trans p.property.2
  have ht : s ∈ Continuity.times 2 := hu ▸ (F.labels_mem w hs).1
  let W := fun y => F.foot w (V (F.X w (s,y)))
  have hz : ∀ᶠ y in 𝓝 (χ p), F.X w (s,y) ∈ U := by
    filter_upwards [hi] with y hy
    exact hy ▸ (χ.symm y).property.1
  have hW : ContDiffAt ℝ ∞ W (χ p) := by
    have hz' := hZ.contDiffAt (E.data.open_set.mem_nhds hz.self_of_nhds)
    have hw : ContDiffAt ℝ ∞ (fun y => F.foot w (Z (F.X w (s,y)))) (χ p) :=
      (EntireGraph.foot_smooth (F.Q w)).contDiffAt.comp (χ p)
        (hz'.comp (χ p) (F.chart w ht).1.contDiffAt)
    refine hw.congr_of_eventuallyEq ?_
    filter_upwards [hz] with y hy using
      congrArg (F.foot w) (he ⟨hy,F.mem w ⟨ht,trivial⟩⟩).symm
  have hV : ∀ᶠ y in 𝓝 (χ p), F.push w s y (W y) = Z (F.X w (s,y)) := by
    filter_upwards [hz] with y hy
    have h₁ : F.X w (s,y) ∈ F.S w := F.mem w ⟨ht,trivial⟩
    have h₂ : F.u (F.X w (s,y),w) = s := F.u_X w (z := (s,y)) ⟨ht,trivial⟩
    have h₃ := F.push_foot w h h₁ _ (hv _ ⟨h₁,h₂⟩)
    rw [h₂,F.foot_X] at h₃
    exact h₃.trans (he ⟨hy,h₁⟩).symm
  have H := derivative_eq_push E.data hχ hp hi ht hW hZ hV (F.foot w a)
  have ha' := F.push_foot w h hs a ha
  rw [hu] at ha'
  rw [hc,ha',E.vectorD_eq p.property.1 hs (section_smooth E.data.open_set hZ)
      (Y := V) (fun _ hy => he hy),E.theta_eq p.property.1 hs,
    he ⟨p.property.1,hs⟩,E.normal_eq p.property.1 hs] at H
  rw [Phase.tangentD,hu,F.projection_fixed w E.positive h hs a ha]
  exact H

end Extension
end Levels

theorem Datum.tangent_connection (H : Datum T CL ε g k F) (hx : x ∈ F.S w)
    (hV : Regular (F.S w) V)
    (hv : ∀ y ∈ F.P w (F.u (x,w)), F.du w y (V y) = 0)
    {a : Ambient} (ha : F.du w x a = 0) :
    F.vectorD g w V x a = F.tangentD g w V x a - F.theta g w x a (V x) • F.N g w x := by
  obtain ⟨O,u,ho,E⟩ := H.extension_at hx
  obtain ⟨W,Z,hw,hxw,hZ,he⟩ := hV x hx
  have hU : O ∩ W ⊆ O := inter_subset_left
  have e : Levels.Extension F g w (O ∩ W) u :=
    ⟨⟨E.data.dim,E.data.metric,E.data.open_set.inter hw,E.data.smooth.mono hU,
      fun y hy => E.data.regular y hy.1⟩,E.positive,fun _ hy => E.agrees ⟨hy.1.1,hy.2⟩⟩
  let p : level (O ∩ W) u (F.u (x,w)) := ⟨x,⟨ho,hxw⟩,E.agrees ⟨ho,hx⟩⟩
  exact e.tangent_connection H.inverse p hx (hZ.mono inter_subset_right)
    (fun _ hy => he ⟨hy.1.2,hy.2⟩) hv ha

end Curvature.Initial.ForcedStrip
