import Curvature.Optical.SignedFaces.Phase
import Curvature.Optical.SignedPhase.Charts

/-!
# Transported charts of a signed optical face

For `st:fd149-2:faces`, `st:fd149-2:chart` and `st:fd149-2:curvature-data`. A chart of the whole
face `H = {U(·,θ) = v}` is a smooth time-preserving diffeomorphism of `[0,S] × ℝ²` onto H with
velocity `nL` and a comparison of the section metric with the flat metric. The angular coordinates
of the phase give such a chart with the constant `9·2⁶`. Every chart is a short null slab. It has
the section metric, the area density and the face measure of `st:short-null:setting`.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.SignedFaces

open Angular (Space Sphere planeAt)
open Heat.Plane (X)
open Lapse (UniformProduct)
open NormalData (Event)
open NormalizedPhase.Interval
open NormalizedPhase.Product (cutClock cut_clock)
open ShortNull (Strip)
open Strategy (Sign)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model
local notation "𝓒" => 𝓘(ℝ,ℝ × X)

variable {S Λ : ℝ} {D : UniformProduct S Λ}

/-- The face `H = {U(·,θ) = v}` of the phase `U = σu_σ`. -/
def face (W : SignedFaces D) (σ : Sign) (θ : Sphere) (v : ℝ) : Set (D.times × Space) :=
  {p | W.U σ (p,θ) = v}

/-- A smooth time-preserving chart `Φ` of `[0,S] × ℝ²` onto the whole face `H = {U(·,θ) = v}`,
a diffeomorphism with velocity `nL` and `K⁻¹I ≤ Φ_t^* g(t) ≤ KI`. -/
structure FaceChart (W : SignedFaces D) (σ : Sign) (θ : Sphere) (v K : ℝ) where
  one_le : 1 ≤ K
  Φ : ℝ × X → D.times × Space
  embedding : Topology.IsEmbedding ((Strip 0 S).restrict Φ)
  image : Φ '' Strip 0 S = W.face σ θ v
  extension : ∀ z ∈ Strip 0 S, ∀ a, Φ z ∈ (extChartAt A a).source →
    Coarea.ExtendsAt ∞ (Strip 0 S) z (extChartAt A a ∘ Φ)
  over_time : ∀ z ∈ Strip 0 S, (Φ z).1.val = z.1
  velocity : ∀ z ∈ Strip 0 S, mfderivWithin 𝓒 A Φ (Strip 0 S) z ((1,0) : ℝ × X) =
    lapse A D.field (cutClock D.times) (Φ z) • (W.phase σ).ell (Φ z) θ
  bounds : ∀ z ∈ Strip 0 S, ∀ w : X,
    K⁻¹ * ‖w‖^2 ≤ D.field (Φ z) (mfderivWithin 𝓒 A Φ (Strip 0 S) z ((0,w) : ℝ × X))
        (mfderivWithin 𝓒 A Φ (Strip 0 S) z ((0,w) : ℝ × X)) ∧
      D.field (Φ z) (mfderivWithin 𝓒 A Φ (Strip 0 S) z ((0,w) : ℝ × X))
        (mfderivWithin 𝓒 A Φ (Strip 0 S) z ((0,w) : ℝ × X)) ≤ K * ‖w‖^2

namespace FaceChart

variable {W : SignedFaces D} {σ : Sign} {θ : Sphere} {v K : ℝ} (C : FaceChart W σ θ v K)
    {z : ℝ × X}

theorem smooth : ContMDiffOn 𝓒 A ∞ C.Φ (Strip 0 S) := fun z hz =>
  contMDiffWithinAt_iff_target.mpr
    ⟨(continuousOn_iff_continuous_restrict.mpr C.embedding.continuous) z hz,
      ((C.extension z hz (C.Φ z) (mem_extChartAt_source _)).regular hz).contMDiffWithinAt⟩

theorem level (hz : z ∈ Strip 0 S) : W.U σ (C.Φ z,θ) = v := by
  have h : C.Φ z ∈ W.face σ θ v := C.image ▸ mem_image_of_mem _ hz
  exact h

/-- The chart is tangent to the levels of the phase. -/
theorem tangent (hz : z ∈ Strip 0 S) (w : ℝ × X) : mvfderiv A (fun q => W.U σ (q,θ)) (C.Φ z)
    (mfderivWithin 𝓒 A C.Φ (Strip 0 S) z w) = 0 := by
  have hd : UniqueDiffWithinAt ℝ (Strip 0 S) z :=
    ((uniqueDiffOn_Icc D.length).prod uniqueDiffOn_univ) z hz
  have he : EqOn ((fun q => W.U σ (q,θ)) ∘ C.Φ) (fun _ => v) (Strip 0 S) :=
    fun y hy => C.level hy
  have hh := mfderiv_comp_mfderivWithin z ((W.U_smooth σ θ).mdifferentiable _)
    ((C.smooth z hz).mdifferentiableWithinAt (by simp)) hd.uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin,fderivWithin_congr he (he hz),
    fderivWithin_const_apply] at hh
  exact (DFunLike.congr_fun hh w).symm

/-- A chart of the face as a short null slab, with the generator `L = T + V`. -/
def slab : ShortNull.Slab A D.field (cutClock D.times) 0 S K where
  ambient := ⟨D.temporal.dimension,transitions,D.temporal.metric,cut_clock,D.temporal.timelike⟩
  lt := D.length
  short := by linarith [D.time]
  lapse_le p _ := by
    rw [D.lapse_eq]
    exact (D.lapse _ (incl_mem p)).2
  one_le := C.one_le
  carrier := W.face σ θ v
  L p := (W.phase σ).ell p θ
  Ψ := C.Φ
  embedding := C.embedding
  image := C.image
  extension := C.extension
  over_time := C.over_time
  velocity := C.velocity
  orthogonal z hz w := by
    have h := ((W.U_phase σ).kernel_iff D.temporal _ θ _).mp (C.tangent hz w)
    rwa [Strichartz.Phase.ell,one_smul,← W.U_L] at h
  bounds := C.bounds

/-- The chart of a face in the angular coordinates of the phase,
`(t,y) ↦ (t,Q_{t,θ}⁻¹(v,y))`. -/
def angular (W : SignedFaces D) (σ : Sign) (θ : Sphere)
    (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) (v : ℝ) : FaceChart W σ θ v (9*2^6) :=
  let N := (W.positive σ).nullSlab θ e (v := v) (r := 0) (s := S) Subset.rfl D.length
  { one_le := N.one_le
    Φ := N.Ψ
    embedding := N.embedding
    image := by
      rw [N.image]
      ext p
      exact ⟨fun h => h.2,fun h => ⟨p.1.property,h⟩⟩
    extension := N.extension
    over_time := N.over_time
    velocity := fun z hz => by
      refine (N.velocity z hz).trans (congrArg _ ?_)
      change (W.U_phase σ).ell (N.Ψ z) θ = _
      rw [Strichartz.Phase.ell,one_smul,W.U_L]
    bounds := N.bounds }

theorem angular_Φ (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) (z : ℝ × X) :
    (angular W σ θ e v).Φ z = (W.positive σ).chart θ e v z := rfl

/-- In the angular chart the coordinate y is the pair of components of `d_ωU` in the basis e. -/
theorem angular_eq (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) (r : D.times) (y : X)
    {f : Space ≃ₘ^∞⟮𝓘(ℝ,Space),𝓘(ℝ,Dispersive.Target θ)⟯ Dispersive.Target θ}
    (hf : ⇑f = opticalMap (P := fun _ => Space) slice (W.U σ) r θ) :
    (angular W σ θ e v).Φ (r,y) = (r,f.symm (WithLp.toLp 2 (v,e.repr.symm y))) :=
  (W.positive σ).chart_eq θ e v r y hf

end FaceChart

end Curvature.Optical.SignedFaces
