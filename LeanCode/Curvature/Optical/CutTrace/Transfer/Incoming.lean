import Curvature.Optical.CutTrace.Rows

/-!
# The incoming form in the same section chart

For `st:a16-null-curvature:trace`, L + B = 2T holds on the closed
product. Differentiate that identity with the ambient connection
and evaluate on the two section columns. This avoids any choice
of extension off a time face.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical

open Sharp (X)
open ClosedData

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "S" => 𝓘(ℝ,E)

namespace ClosedData

variable {a c : ℝ} (d : ClosedData a c E M) {ξ : OpenPartialHomeomorph M E} {p : ℝ × M}

theorem incoming_add (hξ : ξ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain) (hx : p.2 ∈ ξ.source)
    (u : ℝ × E) :
    let z := coords ξ p
    d.covIn ξ (d.BIn ξ) z u + d.covIn ξ (d.LIn ξ) z u =
      d.covIn ξ (d.TIn ξ) z u + d.covIn ξ (d.TIn ξ) z u := by
  intro z
  have he : d.BIn ξ + d.LIn ξ = d.TIn ξ + d.TIn ξ := by
    funext y
    simp [BIn,LIn,TIn]
  have hz : z ∈ cylinder a c E := ClosedData.mem hp.1.1
  have ht := ((d.TIn_ext hξ hp.1 hx).regular hz).differentiableWithinAt (by simp)
  have hl := ((d.LIn_ext hξ hp hx).regular hz).differentiableWithinAt (by simp)
  have hb := ((d.BIn_ext hξ hp hx).regular hz).differentiableWithinAt (by simp)
  have hd := congrArg (fun F => fderivWithin ℝ F (cylinder a c E) z u) he
  rw [fderivWithin_add (unique d.lt z hz) hb hl,
    fderivWithin_add (unique d.lt z hz) ht ht,add_apply,add_apply] at hd
  have hv : d.BIn ξ z + d.LIn ξ z = d.TIn ξ z + d.TIn ξ z := congrFun he z
  rw [covIn_apply,covIn_apply,covIn_apply,add_add_add_comm,hd,
    ← map_add (d.Γ ξ z u),hv,map_add,add_add_add_comm]

end ClosedData

namespace Hodge.Geometry

variable {s : ℝ} (G : Geometry s E M) {z : ℝ × X} {ξ : OpenPartialHomeomorph M E}

local notation "D" => ClosedData.cylinder 0 s X

theorem kP_chart (hξ : ξ ∈ maximalAtlas S ∞ M) (hz : z ∈ D)
    (hx : G.x z ∈ ξ.source) (u v : X) :
    bilinear (G.kP z) u v = G.d.kPIn ξ (G.P.ΦIn ξ z) (G.P.ZIn ξ z u) (G.P.ZIn ξ z v) := by
  have he : bilinear (G.kP z) u v = G.d.k (G.Φ z) (G.Z z u) (G.Z z v) :=
    bilinear_ofBilinear _ _ _
  rw [he,G.d.k_coordinates hξ (G.mem hz).1 hx,G.d.kPIn_apply,
    G.proj_Z hξ hz hx,G.proj_Z hξ hz hx,G.P.ZIn_apply hξ (G.on_face hz) hx,
    G.P.ZIn_apply hξ (G.on_face hz) hx]
  rfl

theorem chiBar_chart (hξ : ξ ∈ maximalAtlas S ∞ M) (hz : z ∈ D)
    (hx : G.x z ∈ ξ.source) (u v : X) :
    bilinear (G.χBar z) u v =
      G.d.chiBarIn ξ (G.P.ΦIn ξ z) (G.P.ZIn ξ z u) (G.P.ZIn ξ z v) := by
  letI := tangent_finite S (G.Φ z).2
  refine (G.chiBar_lift hz u v).symm.trans
    ((G.d.chiBar_coordinates hξ (G.mem hz) hx _ _).trans ?_)
  exact congrArg₂ (fun x y => G.d.chiBarIn ξ (G.P.ΦIn ξ z) x y)
    (G.lift_coordinates hξ hz hx u) (G.lift_coordinates hξ hz hx v)

theorem incoming_form (hz : z ∈ D) (u v : X) :
    bilinear (G.χBar z) u v = -bilinear (G.χ z) u v - 2 * bilinear (G.kP z) u v := by
  let ξ := chartAt E (G.x z)
  have hx : G.x z ∈ ξ.source := mem_chart_source _ _
  have hξ : ξ ∈ maximalAtlas S ∞ M := chart_mem_maximalAtlas _
  let p := G.P.ΦIn ξ z
  have h := congrArg (fun w => G.d.metricIn ξ p w (G.P.ZIn ξ z v))
    (G.d.incoming_add hξ (G.mem hz) hx (G.P.ZIn ξ z u))
  rw [map_add,add_apply,map_add,add_apply] at h
  rw [G.chiBar_chart hξ hz hx,G.chi_chart hξ hz hx,G.kP_chart hξ hz hx,
    G.d.chiBarIn_apply,G.d.chiIn_apply,G.d.kPIn_apply,G.proj_Z hξ hz hx,G.proj_Z hξ hz hx]
  unfold p Transported.ΦIn at h
  simp only [Transported.ΦIn]
  linarith only [h]

end Hodge.Geometry
end Curvature.Optical
