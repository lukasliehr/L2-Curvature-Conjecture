import Curvature.Optical.Hodge.Setting.Contractions

/-!
# The isometry between the parameter plane and the optical screen

In `st:hodge:setting`(1)–(3), both slots of each null second form and
the two traces are those of the intrinsic screen. This includes the
two time faces.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData
open Sharp (X)
open Sharp.Frame (Basis₂)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {z : ℝ × X} {ξ : OpenPartialHomeomorph M E}

local notation "D" => cylinder 0 s X
local notation "S" => 𝓘(ℝ,E)

def lifted (z : ℝ × X) : X →ₗ[ℝ] ClosedData.Tangent E (G.Φ z) :=
  (LinearMap.inr ℝ ℝ _).comp (G.Z z).toLinearMap

theorem lifted_mem (hz : z ∈ D) (u : X) :
    G.lifted z u ∈ (G.d.screen (G.Φ z) (G.mem hz)).plane := by
  rw [Screen.mem]
  constructor
  · exact (G.d.T_pair (G.mem hz) (G.lifted z u)).trans (mul_zero _)
  · change G.d.flat (G.Φ z) (G.mem hz) (G.d.V (G.Φ z)) (0,G.Z z u) = _
    rw [G.d.flat_apply,mul_zero,zero_add]
    exact G.P.V_Z (G.on_face hz) u

/-- Each column is the actual pushforward of the corresponding parameter vector. -/
def lift (hz : z ∈ D) : X ≃ₗ[ℝ] (G.d.screen (G.Φ z) (G.mem hz)).plane := by
  let L := (G.lifted z).codRestrict _ (G.lifted_mem hz)
  have hi : Function.Injective L := by
    intro x y he
    exact G.P.immersion z (G.on_face hz) (congrArg Prod.snd (congrArg Subtype.val he))
  letI := tangent_finite S (G.Φ z).2
  have hr : finrank ℝ X = finrank ℝ (G.d.screen (G.Φ z) (G.mem hz)).plane := by
    rw [(G.d.screen_valid (G.mem hz)).finrank_plane,finrank_prod,finrank_self,
      tangent_finrank (I := S),G.d.interior.dimension,finrank_euclideanSpace_fin]
  exact LinearEquiv.ofBijective L
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) hr).mp hi⟩

theorem lift_apply (hz : z ∈ D) (v : X) : (G.lift hz v).val = (0,G.Z z v) := rfl

theorem lift_pair (hz : z ∈ D) (u v : X) :
    (G.d.screen (G.Φ z) (G.mem hz)).gamma (G.lift hz u) (G.lift hz v) = G.γ z u v := by
  change G.d.flat (G.Φ z) (G.mem hz) (0,G.Z z u) (0,G.Z z v) = _
  rw [G.d.flat_apply,mul_zero,zero_add]
  rfl

theorem lift_ortho (hz : z ∈ D) {e : Basis₂} (he : Observer.OrthoFrame (G.γ z).toBilinForm e) :
    Observer.OrthoFrame (G.d.screen (G.Φ z) (G.mem hz)).gamma (e.map (G.lift hz)) := by
  intro i j
  rw [Basis.map_apply,Basis.map_apply,G.lift_pair]
  exact he i j

theorem lift_coordinates (hξ : ξ ∈ maximalAtlas S ∞ M) (hz : z ∈ D) (hx : G.x z ∈ ξ.source)
    (u : X) : linear hξ hx (G.lift hz u).val = G.P.ZIn ξ z u := by
  rw [G.P.ZIn_apply hξ (G.on_face hz) hx]
  rfl

theorem proj_Z (hξ : ξ ∈ maximalAtlas S ∞ M) (hz : z ∈ D) (hx : G.x z ∈ ξ.source) (u : X) :
    G.d.projIn ξ (G.P.ΦIn ξ z) (G.P.ZIn ξ z u) = G.P.ZIn ξ z u :=
  (G.d.screenIn hξ (G.mem hz) hx).proj_eq (G.P.ZIn_mem hξ (G.on_face hz) hx u)

theorem chi_chart (hξ : ξ ∈ maximalAtlas S ∞ M) (hz : z ∈ D) (hx : G.x z ∈ ξ.source)
    (u v : X) :
    bilinear (G.χ z) u v = G.d.chiIn ξ (G.P.ΦIn ξ z) (G.P.ZIn ξ z u) (G.P.ZIn ξ z v) := by
  rw [χ,G.P.χ_apply,← G.P.formIn_eq hξ (G.on_face hz) hx,G.d.chiIn_apply,
    G.proj_Z hξ hz hx,G.proj_Z hξ hz hx]
  rfl

theorem chi_lift (hz : z ∈ D) (u v : X) :
    letI := tangent_finite S (G.Φ z).2
    bilinear (G.d.chi (G.Φ z) (G.mem hz)) (G.lift hz u).val (G.lift hz v).val =
      bilinear (G.χ z) u v := by
  letI := tangent_finite S (G.Φ z).2
  have hx := mem_chart_source E (G.x z)
  have hξ := chart_mem_maximalAtlas (I := S) (n := ∞) (G.x z)
  refine (G.d.chi_coordinates hξ (G.mem hz) hx _ _).trans ?_
  refine Eq.trans ?_ (G.chi_chart hξ hz hx u v).symm
  exact congrArg₂ (fun x y => G.d.chiIn (chartAt E (G.x z)) (G.P.ΦIn (chartAt E (G.x z)) z) x y)
    (G.lift_coordinates hξ hz hx u) (G.lift_coordinates hξ hz hx v)

theorem chiBar_lift (hz : z ∈ D) (u v : X) :
    letI := tangent_finite S (G.Φ z).2
    bilinear (G.d.chiBar (G.Φ z) (G.mem hz)) (G.lift hz u).val (G.lift hz v).val =
      bilinear (G.χBar z) u v := by
  letI := tangent_finite S (G.Φ z).2
  have hx := mem_chart_source E (G.x z)
  have hξ := chart_mem_maximalAtlas (I := S) (n := ∞) (G.x z)
  erw [G.d.chiBar_coordinates hξ (G.mem hz) hx,G.lift_coordinates hξ hz hx,
    G.lift_coordinates hξ hz hx,χBar,bilinear_ofBilinear]
  rfl

theorem tau_lift (hz : z ∈ D) : G.τ z = G.d.tau (G.Φ z) (G.mem hz) := by
  letI := tangent_finite S (G.Φ z).2
  obtain ⟨e,he⟩ := G.ortho hz
  rw [τ,G.tr_eq hz he,ClosedData.tau,
    (G.d.screen_valid (G.mem hz)).trace_sum (G.lift_ortho hz he)]
  simp only [Basis.map_apply,G.chi_lift hz]

theorem tauBar_lift (hz : z ∈ D) : G.τBar z = G.d.tauBar (G.Φ z) (G.mem hz) := by
  letI := tangent_finite S (G.Φ z).2
  obtain ⟨e,he⟩ := G.ortho hz
  rw [τBar,G.tr_eq hz he,ClosedData.tauBar,
    (G.d.screen_valid (G.mem hz)).trace_sum (G.lift_ortho hz he)]
  simp only [Basis.map_apply,G.chiBar_lift hz]

end Curvature.Optical.Hodge.Geometry
