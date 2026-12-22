import Curvature.Harmonic.CompactBalls
import Curvature.Optical.PhaseSlab.Measures
import Curvature.Optical.PhaseSlab.Screen
import Curvature.Optical.PhaseSlab.SliceConnection

/-!
# The positive phase and its screen coefficients

For `st:error-main:setting`. The structure `Setting` contains the normal product over a closed time
interval and the phase. The outgoing coefficients are the functions χ, ζ, η, κ = ε, δ, d = δ̄,
U = ε̄ and θ of `Jet`. The incoming ones are defined here from `𝐃 L̲`, and all of them are
expressed by the outgoing coefficients through `𝐃L̲ = 2𝐃T - 𝐃L`.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.PhaseSlab

open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)
open ClosedData (coords)
open Slab (side coord)

/-- The slab and the phase of `st:error-main:setting` (1), (2) over `J = [t₀,t₁]`. The metric is
`-n²dt² + g(t)`, and all fields have smooth extensions at the caps. -/
structure Setting (t₀ t₁ : ℝ) (E M : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SecondCountableTopology M] where
  lt : t₀ < t₁
  length : t₁ - t₀ ≤ 1
  slab : NormalSlab (Time.Domain.closedInterval lt) E M
  lapse : ∀ t ∈ Icc t₀ t₁, ∀ x, slab.n (t,x) ≤ 1
  complete : ∀ t (ht : t ∈ Icc t₀ t₁), (slab.riemannian t ht).LengthComplete
  vacuum : slab.Vacuum
  maximal : slab.Maximal
  phase : PositivePhase slab (EuclideanSpace ℝ (Fin 2))
    (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {p : ℝ × M} {θ : A}

section Definitions

/-- The incoming second form `χ̲(X,Y) = g(𝐃_X L̲,Y)` on the screen. -/
def chiB (p : ℝ × M) (θ : A) : Form (ℝ × E) :=
  (D.metric p).bilinearComp ((D.cov p fun q => P.B q θ).comp (P.proj p θ)) (P.proj p θ)

/-- The coefficient `ζ̲(X) = ½g(𝐃_L L̲,X)` on the screen. -/
def zetaB (p : ℝ × M) (θ : A) : Lin (ℝ × E) ℝ :=
  (1/2:ℝ) • (D.metric p (D.cov p (fun q => P.B q θ) (P.L p θ))).comp (P.proj p θ)

/-- The coefficient `ξ̲(X) = ½g(𝐃_{L̲} L̲,X)` on the screen. -/
def xiB (p : ℝ × M) (θ : A) : Lin (ℝ × E) ℝ :=
  (1/2:ℝ) • (D.metric p (D.cov p (fun q => P.B q θ) (P.B p θ))).comp (P.proj p θ)

/-- The trace of `χ̲`. -/
def tauB (p : ℝ × M) (θ : A) : ℝ := trace (D.metric p) (chiB P p θ)

/-- The trace-free part of `χ̲`. -/
def chiBHat (p : ℝ × M) (θ : A) : Form (ℝ × E) :=
  chiB P p θ - (tauB P p θ / 2) • (P.jet p θ).gamma

end Definitions

/-- The time vector is `∂_t = nT`, and `T(t) = n⁻¹`. -/
theorem time_vector (D : NormalSlab J E M) (hp : p.1 ∈ J.carrier) :
    ((1:ℝ),(0:E)) = D.n p • D.T p ∧ (D.T p).1 = (D.n p)⁻¹ :=
  ⟨Prod.ext (mul_inv_cancel₀ (D.positive p.1 hp p.2).ne').symm (smul_zero _).symm,rfl⟩

section Rules

variable [IsManifold 𝓘(ℝ,E) ∞ M] (hp : p.1 ∈ J.carrier) {Y Z : ℝ × M → ℝ × E}
include hp

/-- The covariant derivative is linear on smooth fields. -/
theorem cov_combination (D : NormalSlab J E M) (hY : SmoothVector J Y) (hZ : SmoothVector J Z)
    (a c : ℝ) (X : ℝ × E) : D.cov p (fun q => a • Y q + c • Z q) X =
      a • D.cov p Y X + c • D.cov p Z X := by
  have hχ := preferred_atlas (E := E) p
  have hz : coords (preferred (E := E) p) p ∈ region J (preferred (E := E) p) :=
    mem_region.mpr ⟨hp,(preferred p).map_source (preferred_source p)⟩
  have hd {Y : ℝ × M → ℝ × E} (hY : SmoothVector J Y) :
      HasFDerivWithinAt (rep (preferred p) Y)
        (fderivWithin ℝ (rep (preferred p) Y) (side J.carrier E) (coords (preferred p) p))
        (side J.carrier E) (coords (preferred p) p) :=
    (((hY _ hχ _ hz).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _
      ((isOpen_univ.prod (preferred p).open_target).mem_nhds
        ⟨mem_univ _,(preferred p).map_source (preferred_source p)⟩))).differentiableWithinAt
          (by simp)).hasFDerivWithinAt
  have hr : rep (preferred p) (fun q => a • Y q + c • Z q) = fun z =>
      a • rep (preferred p) Y z + c • rep (preferred p) Z z := funext fun z => by
    simp only [rep,map_add,map_smul]
  have hs : HasFDerivWithinAt
      (fun z => a • rep (preferred p) Y z + c • rep (preferred p) Z z) _ _ _ :=
    ((hd hY).const_smul a).add ((hd hZ).const_smul c)
  have hu : UniqueDiffWithinAt ℝ (side J.carrier E) (coords (preferred p) p) :=
    side_unique J E _ ⟨hp,mem_univ _⟩
  change D.covIn (preferred p) (rep (preferred p) fun q => a • Y q + c • Z q)
    (coords (preferred p) p) X = a • D.covIn (preferred p) (rep (preferred p) Y)
      (coords (preferred p) p) X + c • D.covIn (preferred p) (rep (preferred p) Z)
        (coords (preferred p) p) X
  rw [hr,covIn,hs.fderivWithin hu]
  simp only [covIn,add_apply,smul_apply,ContinuousLinearMap.flip_apply,map_add,map_smul]
  module

variable [IsManifold 𝓘(ℝ,G) ∞ A] (hθ : θ ∈ O)
include hθ

/-- `𝐃L̲ = 2𝐃T - 𝐃L`. -/
theorem cov_B (X : ℝ × E) : D.cov p (fun q => P.B q θ) X =
    (2:ℝ) • (P.jet p θ).DT X - (P.jet p θ).DL X := by
  have he : (fun q => P.B q θ) = fun q => (2:ℝ) • D.T q + (-1:ℝ) • P.L q θ := funext fun q => by
    change D.T q - P.N q θ = (2:ℝ) • D.T q + (-1:ℝ) • (D.T q + P.N q θ)
    module
  rw [he,cov_combination hp D D.smooth_T (P.smooth_L hθ)]
  change (2:ℝ) • D.cov p D.T X + (-1:ℝ) • D.cov p (fun q => P.L q θ) X =
    (2:ℝ) • D.cov p D.T X - D.cov p (fun q => P.L q θ) X
  module

/-- `𝐃N = 𝐃L - 𝐃T`. -/
theorem cov_N (X : ℝ × E) : D.cov p (fun q => P.N q θ) X =
    (P.jet p θ).DL X - (P.jet p θ).DT X := by
  have he : (fun q => P.N q θ) = fun q => (1:ℝ) • P.L q θ + (-1:ℝ) • D.T q := funext fun q => by
    change P.N q θ = (1:ℝ) • (D.T q + P.N q θ) + (-1:ℝ) • D.T q
    module
  rw [he,cov_combination hp D (P.smooth_L hθ) D.smooth_T]
  change (1:ℝ) • D.cov p (fun q => P.L q θ) X + (-1:ℝ) • D.cov p D.T X =
    D.cov p (fun q => P.L q θ) X - D.cov p D.T X
  module

private theorem sharp_proj (a : Lin (ℝ × E) ℝ) (X : ℝ × E) :
    D.metric p ((P.jet p θ).sharp a) (P.proj p θ X) = a (P.proj p θ X) :=
  (P.laws hp hθ).sharp_pair a _

/-- `χ̲ = -2η - χ`. -/
theorem chiB_eq (X Y : ℝ × E) : chiB P p θ X Y =
    -(2 * (P.jet p θ).eta X Y) - (P.jet p θ).chi X Y := by
  change D.metric p (D.cov p (fun q => P.B q θ) (P.proj p θ X)) (P.proj p θ Y) = _
  rw [cov_B P hp hθ,map_sub,map_smul,sub_apply,smul_apply,Jet.eta_apply,Jet.k_apply,
    Jet.chi_apply,smul_eq_mul,mul_neg,neg_neg]
  rfl

/-- `ζ(X) = ½g(𝐃_{L̲} L,X)` on the screen. -/
theorem zeta_eq (X : ℝ × E) : (P.jet p θ).zeta X =
    1/2 * D.metric p (D.cov p (fun q => P.L q θ) (P.B p θ)) (P.proj p θ X) := by
  have hl := P.laws hp hθ
  have h : D.cov p (fun q => P.L q θ) (P.B p θ) = _ := hl.incoming
  have hL : D.metric p (P.jet p θ).L (P.proj p θ X) = 0 := hl.L_pair X
  rw [h,map_add,map_smul,map_smul,add_apply,smul_apply,smul_apply,hL,sharp_proj P hp hθ,
    smul_eq_mul,smul_eq_mul]
  have hz : (P.jet p θ).zeta (P.proj p θ X) = (P.jet p θ).zeta X := hl.zeta_proj X
  rw [hz]
  ring

/-- `ζ̲ = -ε̄`. -/
theorem zetaB_eq (X : ℝ × E) : zetaB P p θ X = -(P.jet p θ).U X := by
  have hl := P.laws hp hθ
  have hT : (P.jet p θ).DT (P.L p θ) = _ := hl.time_along
  have hL : (P.jet p θ).DL (P.L p θ) = _ := hl.generator.1
  have h1 : D.metric p (P.jet p θ).L (P.proj p θ X) = 0 := hl.L_pair X
  have h2 : D.metric p (P.jet p θ).N (P.proj p θ X) = 0 := hl.N_pair X
  have hz : (P.jet p θ).U (P.proj p θ X) = (P.jet p θ).U X := hl.U_proj X
  change 1/2 * D.metric p (D.cov p (fun q => P.B q θ) (P.L p θ)) (P.proj p θ X) = _
  rw [cov_B P hp hθ,hT,hL]
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,h1,h2,sharp_proj P hp hθ,hz]
  ring

/-- `ξ̲ = ε + d log n - ζ` on the screen. -/
theorem xiB_eq (X : ℝ × E) : xiB P p θ X =
    (P.jet p θ).kappa X + (P.jet p θ).v X - (P.jet p θ).zeta X := by
  have hl := P.laws hp hθ
  have hT : (P.jet p θ).DT (P.L p θ) = _ := hl.time_along
  have hB : (P.jet p θ).DL (P.B p θ) = _ := hl.incoming
  have hs : P.B p θ = (2:ℝ) • D.T p - P.L p θ := by
    change D.T p - P.N p θ = (2:ℝ) • D.T p - (D.T p + P.N p θ)
    module
  have hA : D.metric p ((P.jet p θ).DT (D.T p)) (P.proj p θ X) = (P.jet p θ).v X := by
    have h := hl.acceleration (P.proj p θ X)
    have h0 : (P.jet p θ).g (P.jet p θ).T (P.proj p θ X) = 0 := hl.T_pair X
    rw [h0,mul_zero,add_zero] at h
    exact h
  have h1 : D.metric p (P.jet p θ).L (P.proj p θ X) = 0 := hl.L_pair X
  have h2 : D.metric p (P.jet p θ).N (P.proj p θ X) = 0 := hl.N_pair X
  have hz : (P.jet p θ).U (P.proj p θ X) = (P.jet p θ).U X := hl.U_proj X
  have hz' : (P.jet p θ).zeta (P.proj p θ X) = (P.jet p θ).zeta X := hl.zeta_proj X
  have hD : (P.jet p θ).DT (P.B p θ) = (2:ℝ) • (P.jet p θ).DT (D.T p) -
      (-(P.jet p θ).d • (P.jet p θ).N - (P.jet p θ).sharp (P.jet p θ).U) := by
    rw [← hT,hs,map_sub,map_smul]
  change 1/2 * D.metric p (D.cov p (fun q => P.B q θ) (P.B p θ)) (P.proj p θ X) = _
  rw [cov_B P hp hθ,hD,hB]
  simp only [map_sub,map_add,map_smul,sub_apply,add_apply,smul_apply,smul_eq_mul,h1,h2,hA,
    sharp_proj P hp hθ,hz,hz',Jet.U_apply]
  ring

/-- `θ(X,Y) = g(∇_X N,Y) = χ(X,Y) + k(X,Y)` on the screen, with the slice connection. -/
theorem theta_eq (X Y : ℝ × E) : (P.jet p θ).theta X Y =
    D.slice p (covE D p (fun q => normal P q θ) (P.proj p θ X)) (P.proj p θ Y).2 := by
  have h1 : (P.proj p θ Y).1 = 0 :=
    ((mem_screen P hp hθ).mp (proj_mem P hp hθ Y)).1
  have h : D.slice p (covE D p (fun q => normal P q θ) (P.proj p θ X)) (P.proj p θ Y).2 =
      D.metric p (D.cov p (fun q => P.N q θ) (P.proj p θ X)) (P.proj p θ Y) := by
    rw [metric_slice D,h1,mul_zero,zero_add]
    rfl
  rw [h,cov_N P hp hθ,map_sub,sub_apply]
  change (P.jet p θ).chi X Y + (P.jet p θ).eta X Y = _
  rw [Jet.chi_apply,Jet.eta_apply,Jet.k_apply]
  exact (sub_eq_add_neg _ _).symm

/-- The coefficients of `st:error-main:setting` (3) on screen vectors. -/
theorem coefficients {X Y : ℝ × E} (hX : X ∈ screen P p θ) (hY : Y ∈ screen P p θ) :
    (P.jet p θ).chi X Y = D.metric p (D.cov p (fun q => P.L q θ) X) Y ∧
      chiB P p θ X Y = D.metric p (D.cov p (fun q => P.B q θ) X) Y ∧
      (P.jet p θ).zeta X = 1/2 * D.metric p (D.cov p (fun q => P.L q θ) (P.B p θ)) X ∧
      zetaB P p θ X = 1/2 * D.metric p (D.cov p (fun q => P.B q θ) (P.L p θ)) X ∧
      xiB P p θ X = 1/2 * D.metric p (D.cov p (fun q => P.B q θ) (P.B p θ)) X ∧
      (P.jet p θ).delta = D.k p (normal P p θ) (normal P p θ) ∧
      (P.jet p θ).kappa X = D.k p X.2 (normal P p θ) ∧
      (P.jet p θ).eta X Y = D.k p X.2 Y.2 ∧
      (P.jet p θ).d = (P.jet p θ).delta - diff J P.logn p (P.N p θ) ∧
      (P.jet p θ).U X = (P.jet p θ).kappa X - diff J P.logn p X ∧
      (P.jet p θ).theta X Y = (P.jet p θ).chi X Y + (P.jet p θ).eta X Y ∧
      (P.jet p θ).theta X Y = D.slice p (covE D p (fun q => normal P q θ) X) Y.2 := by
  have hX' : P.proj p θ X = X := proj_of_mem P hX
  have hY' : P.proj p θ Y = Y := proj_of_mem P hY
  have hsX : X = ((0:ℝ),X.2) := Prod.ext ((mem_screen P hp hθ).mp hX).1 rfl
  have hsY : Y = ((0:ℝ),Y.2) := Prod.ext ((mem_screen P hp hθ).mp hY).1 rfl
  have hl := P.laws hp hθ
  refine ⟨?_,?_,?_,?_,?_,rfl,?_,?_,rfl,?_,rfl,?_⟩
  · conv_rhs => rw [← hX',← hY']
    rfl
  · conv_rhs => rw [← hX',← hY']
    rfl
  · rw [zeta_eq P hp hθ,hX']
  · conv_rhs => rw [← hX']
    rfl
  · conv_rhs => rw [← hX']
    rfl
  · have h := hl.k_N X
    have hp' : (P.jet p θ).proj X = X := hX'
    rw [hp'] at h
    rw [← h]
    conv_lhs => rw [hsX]
    exact P.jet_k X.2 (normal P p θ)
  · have h : (P.jet p θ).eta X Y = (P.jet p θ).k X Y := by
      rw [Jet.eta_apply,show (P.jet p θ).proj X = X from hX',show (P.jet p θ).proj Y = Y from hY']
    rw [h]
    conv_lhs => rw [hsX,hsY]
    exact P.jet_k X.2 Y.2
  · rw [Jet.U_apply,Jet.v_apply,show (P.jet p θ).proj X = X from hX']
    rfl
  · rw [theta_eq P hp hθ,hX',hY']

/-- The gradient of the phase is null: `𝐠⁻¹(du,du) = 0`. -/
theorem gradient_null : (D.metric p).inverse (diff J (P.phase θ) p) =
      -((P.b p θ)⁻¹ • P.L p θ) ∧
    diff J (P.phase θ) p ((D.metric p).inverse (diff J (P.phase θ) p)) = 0 := by
  have hl := P.laws hp hθ
  have h : (D.metric p).inverse (diff J (P.phase θ) p) = -((P.b p θ)⁻¹ • P.L p θ) := by
    refine hl.invertible.injective (ContinuousLinearMap.ext fun X => ?_)
    have h1 := DFunLike.congr_fun (hl.invertible.self_apply_inverse (diff J (P.phase θ) p)) X
    refine h1.trans ((du_pair P hp hθ X).trans ?_)
    change _ = D.metric p (-((P.b p θ)⁻¹ • P.L p θ)) X
    rw [map_neg,map_smul,neg_apply,smul_apply,smul_eq_mul]
  refine ⟨h,?_⟩
  rw [h,map_neg,map_smul,du_L P hp hθ,smul_zero,neg_zero]

end Rules

end Curvature.Optical.PhaseSlab
