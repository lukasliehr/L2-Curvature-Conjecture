import Curvature.Optical.MassiveShear.Coefficients.Frame
import Curvature.Optical.MassiveShear.Coefficients.Inverse

/-!
# The optical coordinates of a patch as arrays

For `st:fd116-1:coefficients`. In the components of the frame the optical coordinates are
`Φ = (t,0,0)+Ox+𝓔`, where `𝓔` consists of the phase error and its two angular derivatives and has
order `1/2`. Hence `D_xΦ-O` has order `3/2`, `∂_θΦ` at a fixed position has order `-1`, and the
coordinates at a fixed time and angle are a diffeomorphism.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open Dispersive (angularD)
open NormalData (Ψ)
open NormalizedPhase (labelIso labelIso_zero labelIso_succ)
open Sharp (X)
open Slab (Germ side)
open Sobolev (axis)

namespace Geometry

variable {S : ℝ} (G : Geometry S) (P : Patch)

/-- The optical coordinates `Φ_{t,θ}(x) = (u,y°)` in the frame of a patch. -/
def mapA (z : ℝ × Space × X) : ℝ × X :=
  join (labelIso (P.a (P.ang z.2.2)) (Ψ G.phase.u z.1 (P.ang z.2.2) z.2.1))

theorem mapA_fst (z : ℝ × Space × X) : (G.mapA P z).1 = G.phaseA P z :=
  labelIso_zero (P.a (P.ang z.2.2)) _

theorem mapA_snd (z : ℝ × Space × X) (m : Fin 2) : (G.mapA P z).2 m =
    angularD (fun ν => G.phase.u (z.1,z.2.1,ν)) (P.ang z.2.2) (P.a (P.ang z.2.2) m) :=
  labelIso_succ _ _ m

variable {z : ℝ × Space × X}

/-- The plane components are the angular derivatives of the phase in the coordinates. -/
theorem mapA_snd_eq (hz : z ∈ (G.box P.toWindow).dom) (m : Fin 2) :
    (G.mapA P z).2 m = sθ (G.phaseA P) z (P.vel m z.2.2) := by
  obtain ⟨t,x,ϑ⟩ := z
  rw [mapA_snd]
  have hd := Symbol.hasFDerivAt_angle (G.phaseA_smooth P) hz.1 x hz.2.2
  rw [← hd.fderiv]
  exact P.angular_comp (f := fun ν => G.phase.u (t,x,ν)) hz.2.2 hd.differentiableAt m

/-- The phase error with its angular derivatives in the frame. -/
def errorE (z : ℝ × Space × X) : ℝ × X :=
  (G.errorA P z,∑ m, sθ (G.errorA P) z (P.vel m z.2.2) • (axis m : X))

/-- The optical coordinates differ from the flat ones by the phase error. -/
theorem mapA_eq (hz : z ∈ (G.box P.toWindow).dom) :
    G.mapA P z = (z.1,0) + P.frameL z.2.2 z.2.1 + G.errorE P z := by
  refine Prod.ext ?_ (PiLp.ext fun m => ?_)
  · rw [mapA_fst]
    change _ = z.1 + ⟪P.dir z.2.2,z.2.1⟫ + G.errorA P z
    rw [errorA_eq,real_inner_comm]
    ring
  · rw [G.mapA_snd_eq P hz]
    change _ = ((0:X) + (P.frameL z.2.2 z.2.1).2 + (G.errorE P z).2) m
    rw [zero_add,PiLp.add_apply,P.frameL_snd]
    change _ = _ + (∑ m, sθ (G.errorA P) z (P.vel m z.2.2) • (axis m : X)) m
    rw [sum_axis_apply]
    obtain ⟨t,x,ϑ⟩ := z
    have h₁ := Symbol.hasFDerivAt_angle (G.phaseA_smooth P) hz.1 x hz.2.2
    have h₂ := Symbol.hasFDerivAt_angle (G.errorA_smooth P) hz.1 x hz.2.2
    have h₃ : HasFDerivAt (fun η => ⟪x,P.dir η⟫)
        ((innerSL ℝ x).comp (fderiv ℝ P.dir ϑ)) ϑ :=
      (innerSL ℝ x).hasFDerivAt.comp ϑ ((P.dir_smooth.contDiffAt
        (P.isOpen.mem_nhds hz.2.2)).differentiableAt (by simp)).hasFDerivAt
    have h₄ := h₂.unique ((h₁.sub_const t).sub h₃)
    have h₅ := DFunLike.congr_fun h₄ (P.vel m ϑ)
    change sθ (G.errorA P) (t,x,ϑ) (P.vel m ϑ) =
      sθ (G.phaseA P) (t,x,ϑ) (P.vel m ϑ) - ⟪x,fderiv ℝ P.dir ϑ (P.vel m ϑ)⟫ at h₅
    rw [P.dir_vel hz.2.2,real_inner_comm] at h₅
    change sθ (G.phaseA P) (t,x,ϑ) (P.vel m ϑ) = _ + sθ (G.errorA P) (t,x,ϑ) (P.vel m ϑ)
    rw [h₅]
    ring

section Exterior

variable {G} (h : G.Exterior)
include h

theorem Exterior.errorE : Symbol (G.box P.toWindow) (1/2) (G.errorE P) := by
  refine (h.error P).prodMk (Symbol.sum _ fun m _ => ?_)
  have h₁ := (h.error P).dθ.clm_apply (Symbol.angle (B := G.box P.toWindow) (P.vel_smooth m))
  exact (h₁.smul (Symbol.constant (axis m : X))).cast (by norm_num)

/-- The optical coordinates have order `-1`. -/
theorem Exterior.mapA : Symbol (G.box P.toWindow) (-1) (G.mapA P) := by
  have h₁ : Symbol (G.box P.toWindow) (-1) fun z => ((z.1,0) : ℝ × X) :=
    (Symbol.time.post (.inl ℝ ℝ X)).mono (by norm_num)
  have h₂ := (Symbol.angle (B := G.box P.toWindow) P.frameL_smooth).clm_apply Symbol.position
  exact ((h₁.add (h₂.cast (by norm_num))).add ((h.errorE P).mono (by norm_num))).congr
    fun z hz => G.mapA_eq P hz

/-- The angular derivative of the coordinates at a fixed position. -/
theorem Exterior.map_angle : Symbol (G.box P.toWindow) (-1) (sθ (G.mapA P)) := (h.mapA P).dθ

/-- The spatial differential of the coordinates is flat up to order `3/2`. -/
theorem Exterior.mapA_sub :
    Symbol (G.box P.toWindow) (3/2) fun z => sx (G.mapA P) z - P.frameL z.2.2 := by
  refine ((h.errorE P).dx.cast (by norm_num)).congr fun z hz => ?_
  obtain ⟨t,x,ϑ⟩ := z
  have h₁ := Symbol.hasFDerivAt_position (h.mapA P).smooth hz.1 x hz.2.2
  have h₂ := Symbol.hasFDerivAt_position (h.errorE P).smooth hz.1 x hz.2.2
  have h₃ := ((P.frameL ϑ).hasFDerivAt.const_add ((t,0) : ℝ × X)).add h₂
  rw [sub_eq_iff_eq_add']
  exact h₁.unique (h₃.congr_of_eventuallyEq
    (.of_forall fun y => G.mapA_eq P (z := (t,y,ϑ)) ⟨hz.1,mem_univ _,hz.2.2⟩))

theorem Exterior.mapA_zero : Symbol (G.box P.toWindow) 0 (sx (G.mapA P)) :=
  (h.mapA_sub P).of_sub (by norm_num) (Symbol.angle P.frameL_smooth)

end Exterior

section Coordinates

variable {G} (hc : G.Coordinates) {t : ℝ} (ht : t ∈ Icc 0 S) (ϑ : X)
include hc ht

/-- At fixed time and angle the optical coordinates are a diffeomorphism. -/
theorem Coordinates.chart : ∃ e : Space ≃ₘ[ℝ] (ℝ × X), ∀ x, e x = G.mapA P (t,x,ϑ) := by
  obtain ⟨e,he⟩ := hc.diffeo t ht (P.ang ϑ)
  let L : PhaseSpace (P.ang ϑ) ≃L[ℝ] ℝ × X :=
    (labelIso (P.a (P.ang ϑ))).toContinuousLinearEquiv.trans join
  refine ⟨e.trans L.toDiffeomorph,fun x => ?_⟩
  change join (labelIso _ (e x)) = _
  rw [he]
  rfl

theorem Coordinates.bijective : Function.Bijective fun x => G.mapA P (t,x,ϑ) := by
  obtain ⟨e,he⟩ := hc.chart P ht ϑ
  have h : (fun x => G.mapA P (t,x,ϑ)) = e := funext fun x => (he x).symm
  rw [h]
  exact e.bijective

end Coordinates

end Geometry
end Curvature.Optical.MassiveShear
