import Curvature.Optical.Buffer.Angular.OrdinaryNormal
import Curvature.Optical.Buffer.Angular.RayCoefficients
import Curvature.Optical.FixedFace.Broad.FirstAngular
import Curvature.Optical.PhaseSlab.ScreenFields

/-!
# First angular derivatives on a prepared face, `st:fd093-1:first`

With `A = d_ωN` and the constant M of `st:first-angular:broad-transfer:main` the traces of
`∇A,d_ωχ,d_ωζ` have sum at most `2Mη`. The variations keep all spatial slots, and their time slots
vanish. Every column occurs in one row of the broad estimate on the level `-v` of `U₋`, and the
slice derivative of a column is at most the derivative `𝐃W` in observer length. The face and
section norms of each field are at most `8Mη`.
-/

open Finset MeasureTheory Module Set
open scoped ContDiff ENNReal Manifold
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)
open Dispersive (angularD)
open FixedFace (FaceDirection TurnLength broad_transfer turnObserver turnObserver_basis
  turnObserver_nonneg turnSize_sq turnObserver_le vsize_nonneg)
open PhaseSlab (covE covE_projection normalD observer planeBasis vsize)

/-! ### The slice derivative of a spatial field -/

section Slice

variable {J : Time.Domain} {D : NormalSlab J Space Space} {p : ℝ × Space}

variable (D p) in
/-- The Hilbert--Schmidt length of an endomorphism of the slice tangent space, from its extension by
projection. -/
def sliceLength (A₀ : Space →L[ℝ] Space) : ℝ :=
  turnObserver D p (((ContinuousLinearMap.inr ℝ ℝ Space).comp A₀).comp (.snd ℝ ℝ Space))

theorem sliceLength_nonneg (A₀ : Space →L[ℝ] Space) : 0 ≤ sliceLength D p A₀ :=
  turnObserver_nonneg _

variable (hp : p.1 ∈ J.carrier)
include hp

theorem vsize_spatial (v : Space) : vsize D p ((0:ℝ),v) ^ 2 = D.slice p v v := by
  rw [vsize,PhaseSlab.observer_slice D hp,Real.sq_sqrt]
  rcases eq_or_ne v 0 with rfl | h
  · rw [map_zero]
  · exact (PhaseSlab.slice_pos D hp h).le

/-- The square sum over an orthonormal basis of the slice. -/
theorem sliceLength_sq {b : Basis (Fin 3) ℝ Space}
    (hb : Observer.OrthoFrame (D.slice p).toBilinForm b) (A₀ : Space →L[ℝ] Space) :
    sliceLength D p A₀ ^ 2 = ∑ i, D.slice p (A₀ (b i)) (A₀ (b i)) := by
  obtain ⟨c,h₀,h₁,hc⟩ := PhaseSlab.adapted_frame D hp hb
  rw [sliceLength,turnObserver_basis hp _ hc,Fin.sum_univ_succ,h₀]
  have h₂ : (((ContinuousLinearMap.inr ℝ ℝ Space).comp A₀).comp (.snd ℝ ℝ Space)) (D.T p) = 0 := by
    change ((0:ℝ),A₀ 0) = 0
    rw [map_zero]
    rfl
  rw [h₂,vsize,map_zero,Real.sqrt_zero,sq,zero_mul,zero_add]
  refine sum_congr rfl fun i _ => ?_
  rw [h₁]
  exact vsize_spatial hp _

/-- The slice derivative of a spatial field is the spatial part of its covariant derivative. -/
theorem covE_snd (Y : ℝ × Space → Space) (X : ℝ × Space) :
    covE D p Y X = (D.cov p (fun q => ((0:ℝ),Y q)) X).2 := by
  refine (congrArg Prod.snd (covE_projection D hp Y X)).trans ?_
  change _ + _ • (0:Space) = _
  rw [smul_zero,add_zero]

/-- The projection to the slice does not increase the observer length of a derivative. -/
theorem vsize_covE_le (Y : ℝ × Space → Space) (X : ℝ × Space) :
    vsize D p ((0:ℝ),covE D p Y X) ≤ vsize D p (D.cov p (fun q => ((0:ℝ),Y q)) X) := by
  refine (sq_le_sq₀ (vsize_nonneg D _) (vsize_nonneg D _)).mp ?_
  rw [vsize_spatial hp,PhaseSlab.vsize_sq D hp,PhaseSlab.observer_split D hp,covE_snd hp]
  nlinarith [mul_nonneg (sq_nonneg (D.n p))
    (sq_nonneg (D.cov p (fun q => ((0:ℝ),Y q)) X).1)]

theorem sliceLength_cov_le (Y : ℝ × Space → Space) :
    sliceLength D p ((covE D p Y).comp (.inr ℝ ℝ Space)) ≤
      turnObserver D p (D.cov p fun q => ((0:ℝ),Y q)) := by
  refine (sq_le_sq₀ (sliceLength_nonneg _) (turnObserver_nonneg _)).mp ?_
  obtain ⟨b,hb⟩ := PhaseSlab.exists_slice_frame D hp
  obtain ⟨c,-,h₁,hc⟩ := PhaseSlab.adapted_frame D hp hb
  rw [sliceLength_sq hp hb,turnObserver_basis hp _ hc,Fin.sum_univ_succ (n := 3)]
  refine le_add_of_nonneg_of_le (sq_nonneg _) (sum_le_sum fun i _ => ?_)
  rw [h₁,← vsize_spatial hp]
  exact pow_le_pow_left₀ (vsize_nonneg D _) (vsize_covE_le hp Y _) 2

end Slice

/-! ### The columns of the angular derivatives -/

namespace Face

variable (f : Face) {S Λ : ℝ} (B : BufferSlab S Λ) (e : planeAt f.θ) (p : ℝ × Space)

/-- `|∇(A[e])|` for the slice connection. -/
def slopeA : ℝ := sliceLength B.slab p (f.nablaA B p e)

/-- `|d_ωχ[e]|` with both spatial slots. -/
def turnChi : ℝ := PhaseSlab.size B.slab p (two (f.dchi B p e))

/-- `|d_ωζ[e]|` with the spatial slot. -/
def turnZeta : ℝ := PhaseSlab.size B.slab p (one (f.dzeta B p e))

/-- The variation `𝔠[e]`, which is `d_ωχ[e]` projected back to the screen in both slots. -/
def shearTurn : Form (ℝ × Space) := B.phase.dchi p f.θ (direction f.θ e)

/-- `|𝔠[e]|`. -/
def screenChi : ℝ := B.phase.size p f.θ (two (f.shearTurn B e p))

/-- `|𝐃_P(A[e])|` over a screen orthonormal pair, with observer length of the values. -/
def screenA : ℝ := √(∑ i, vsize B.slab p
  (B.slab.cov p (fun q => ((0:ℝ),f.A B q e)) (B.phase.somePair p f.θ i)) ^ 2)

/-- `|F| = (Σ_a |F[e_a]|²)^{1/2}` over a round orthonormal basis. -/
def columns (ℓ : planeAt f.θ → ℝ × Space → ℝ) : ℝ × Space → ℝ≥0∞ := fun p =>
  ENNReal.ofReal √(∑ a, ℓ (planeBasis f.θ a) p ^ 2)

/-- The list `∇A,d_ωχ,d_ωζ`. -/
def angularList : Fin 3 → ℝ × Space → ℝ≥0∞ :=
  ![f.columns (f.slopeA B),f.columns (f.turnChi B),f.columns (f.turnZeta B)]

theorem shearTurn_apply {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (X Y : ℝ × Space) :
    f.shearTurn B e p X Y = f.dchi B p e (B.phase.proj p f.θ X) (B.phase.proj p f.θ Y) :=
  PhaseSlab.dchi_apply hp e X Y

/-- A linear function which vanishes on a family vanishes on its angular derivative. -/
theorem angular_vanish {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {θ : Sphere}
    {g : Sphere → V} (hg : ContMDiffAt (𝓡 2) 𝓘(ℝ,V) ∞ g θ) (L : V →L[ℝ] ℝ)
    (h : ∀ ν, L (g ν) = 0) (e : planeAt θ) : L (angularD g θ e) = 0 := by
  rw [← PhaseSlab.angularD_clm L hg e,show (fun ν => L (g ν)) = fun _ => (0:ℝ) from funext h,
    ← angular_direction]
  exact congrArg (fun A₀ : TangentSpace 𝓘(ℝ,Angular.ChartPlane) θ →L[ℝ] ℝ => A₀ (direction θ e))
    (mfderiv_const (I := 𝓘(ℝ,Angular.ChartPlane)) (I' := 𝓘(ℝ,ℝ)) (c := (0:ℝ)))

/-- The time slots of the variations vanish. -/
theorem turn_time {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (X : ℝ × Space) :
    f.dchi B p e (B.slab.T p) X = 0 ∧ f.dchi B p e X (B.slab.T p) = 0 ∧
      f.dzeta B p e (B.slab.T p) = 0 := by
  have hc := PhaseSlab.chi_smooth (P := B.phase) (θ := f.θ) hp
  have hz : ContMDiffAt (𝓡 2) 𝓘(ℝ,Lin (ℝ × Space) ℝ) ∞ (fun ν => (B.phase.jet p ν).zeta) f.θ :=
    PhaseSlab.jet_smooth hp (φ := Jet.zeta) LocalOptics.smooth_zeta
  have ht (ν : Sphere) : (B.phase.jet p ν).proj (B.slab.T p) = 0 :=
    (B.phase.laws hp (mem_univ ν)).proj_T
  let L (Y : ℝ × Space) : Lin (ℝ × Space) ℝ →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ Y
  let L₂ (Y : ℝ × Space) : Form (ℝ × Space) →L[ℝ] Lin (ℝ × Space) ℝ :=
    ContinuousLinearMap.apply ℝ (Lin (ℝ × Space) ℝ) Y
  refine ⟨angular_vanish hc ((L X).comp (L₂ (B.slab.T p))) (fun ν => ?_) e,
    angular_vanish hc ((L (B.slab.T p)).comp (L₂ X)) (fun ν => ?_) e,
      angular_vanish hz (L (B.slab.T p)) (fun ν => ?_) e⟩
  · exact ((B.phase.laws hp (mem_univ ν)).chi_proj_left (B.slab.T p) X).symm.trans
      (by rw [ht,map_zero]; rfl)
  · exact ((B.phase.laws hp (mem_univ ν)).chi_proj_right X (B.slab.T p)).symm.trans
      (by rw [ht,map_zero])
  · exact ((B.phase.laws hp (mem_univ ν)).zeta_proj (B.slab.T p)).symm.trans
      (by rw [ht,map_zero])

end Face

namespace SignedFace

variable {K Λ : ℝ} (F : SignedFace K Λ) (e : planeAt F.face.θ) (he : ‖e‖ = 1) {q : ℝ × Space}
    (hq : q.1 ∈ Icc 0 F.S)
include hq

theorem turnChi_eq : F.face.turnChi F.B e q = (F.direction e he).length .chi q := by
  have h : F.face.dchi F.B q e = (F.direction e he).chiTurn q := by
    refine Eq.trans ?_ (angular_direction _ F.face.θ e).symm
    exact congrArg (fun g => angularD g F.face.θ e)
      (funext fun ν => congrArg Jet.chi ((F.same e he).jet hq ν).symm)
  rw [Face.turnChi,h]
  exact (F.product.size hq _).symm

theorem turnZeta_eq : F.face.turnZeta F.B e q = (F.direction e he).length .zeta q := by
  have h : F.face.dzeta F.B q e = (F.direction e he).zetaTurn q := by
    refine Eq.trans ?_ (angular_direction _ F.face.θ e).symm
    exact congrArg (fun g => angularD g F.face.θ e)
      (funext fun ν => congrArg Jet.zeta ((F.same e he).jet hq ν).symm)
  rw [Face.turnZeta,h]
  exact (F.product.size hq _).symm

theorem screenChi_eq : F.face.screenChi F.B e q = (F.direction e he).length .C q := by
  have h₁ := (F.same e he).dchi hq F.face.θ (AngularGeometry.direction F.face.θ e)
  exact (congrArg (fun C => F.B.phase.size q F.face.θ (two C)) h₁.symm).trans
    ((F.same e he).size hq F.face.θ _).symm

theorem W_eq : (F.direction e he).W q = ((0:ℝ),F.face.A F.B q e) := by
  refine ((F.same e he).W hq F.face.θ (AngularGeometry.direction F.face.θ e)).trans ?_
  refine (angular_direction _ F.face.θ e).trans ?_
  exact PhaseSlab.angularD_clm (ContinuousLinearMap.inr ℝ ℝ Space)
    (PhaseSlab.normal_smooth F.B.phase hq (mem_univ F.face.θ)) e

theorem DW_eq : (F.direction e he).DW q =
    F.B.slab.cov q fun p => ((0:ℝ),F.face.A F.B p e) :=
  F.product.cov hq fun _ hp => F.W_eq e he hp

theorem observer_same (A₀ : (ℝ × Space) →L[ℝ] ℝ × Space) :
    turnObserver F.broad.slab.product q A₀ = turnObserver F.B.slab q A₀ := by
  rw [turnObserver,turnObserver,F.product.observer hq]
  exact F.product.size hq _

/-- `|∇(A[e])| ≤ |𝐃W|`. -/
theorem slopeA_le : F.face.slopeA F.B e q ≤ (F.direction e he).length .DW q := by
  refine (sliceLength_cov_le hq _).trans ?_
  rw [← F.DW_eq e he hq,← F.observer_same hq]
  exact turnObserver_le (P := (F.direction e he).wave) hq (mem_univ _) _

/-- `|𝐃_P(A[e])| ≤ |𝐃W|`. -/
theorem screenA_le : F.face.screenA F.B e q ≤ (F.direction e he).length .DW q := by
  obtain ⟨b,-,-,hb,-⟩ := FixedFace.observer_frame (P := F.B.phase) hq (mem_univ F.face.θ)
  have hs : F.B.phase.ScreenPair q F.face.θ (F.B.phase.somePair q F.face.θ) := by
    have h : ∃ g, F.B.phase.ScreenPair q F.face.θ g := ⟨_,hb⟩
    rw [PositivePhase.somePair,dif_pos h]
    exact h.choose_spec
  have hs' := ((F.same e he).screenPair hq F.face.θ _).mpr hs
  have hv (X : ℝ × Space) : vsize F.broad.slab.product q X = vsize F.B.slab q X := by
    rw [vsize,vsize,F.product.observer hq]
    rfl
  refine Real.sqrt_le_iff.mpr ⟨(F.direction e he).length_nonneg _ _,?_⟩
  refine le_trans ?_ (turnSize_sq (P := (F.direction e he).wave) hq (mem_univ _) hs' _).ge
  refine le_add_of_nonneg_of_le (by positivity) (sum_le_sum fun i _ => ?_)
  rw [← F.DW_eq e he hq,← hv]
  rfl

end SignedFace

end Curvature.Optical.Buffer
