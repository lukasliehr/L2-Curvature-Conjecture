import Curvature.Optical.MassiveShear.Radial

/-!
# Projected first-order commutators

The two formulas of `st:a19-massive-shear:commutators`, for screen tensors of every rank on a slab
in a vacuum, at every point including the caps. The derivative slot comes first, and every slot may
be filled with an arbitrary vector since both sides only see its projection.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Bel.Null (Index)
open Chart (Form Lin)
open Function (update)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O}
    {p : ℝ × M} {θ : A} {r : ℕ}

/-- The commutator `[D_Z,d_P]F`, with the derivative slot of `d_P` in front. -/
def radialCommutator (P : PositivePhase D G O) (F : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ) (p : ℝ × M)
    (θ : A) : (ℝ × E) [×(r+1)]→L[ℝ] ℝ :=
  P.DP θ (P.nabla θ fun p => F p θ) p (radial P θ p) -
    P.nabla θ (fun p' => P.DP θ (fun p => F p θ) p' (radial P θ p')) p

/-- The commutator `[D_ω,d_P]F` in the direction `ϑ`, with the derivative slot in front. -/
def angularCommutator (P : PositivePhase D G O) (F : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ)
    (p : ℝ × M) (θ : A) (ϑ : TangentSpace 𝓘(ℝ,G) θ) : (ℝ × E) [×(r+1)]→L[ℝ] ℝ :=
  P.dang p (fun θ' => P.nabla θ' (fun p' => F p' θ') p) θ ϑ -
    P.nabla θ (fun p' => P.dang p' (F p') θ ϑ) p

variable (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) {F : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ}
include hp hθ

theorem pull_proj (S : (ℝ × E) [×r]→L[ℝ] ℝ) (m : Fin r → ℝ × E) :
    AngularGeometry.pull (P.proj p θ) S (fun i => P.proj p θ (m i)) =
      AngularGeometry.pull (P.proj p θ) S m :=
  congrArg S (funext fun i => (P.laws hp hθ).proj_proj (m i))

theorem DP_proj (T : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) (X : ℝ × E) (m : Fin r → ℝ × E) :
    P.DP θ T p X (fun i => P.proj p θ (m i)) = P.DP θ T p X m := pull_proj hp hθ _ m

theorem nabla_proj (T : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) (m : Fin (r+1) → ℝ × E) :
    P.nabla θ T p (fun i => P.proj p θ (m i)) = P.nabla θ T p m := by
  rw [nabla_apply,nabla_apply,show P.proj p θ (P.proj p θ (m 0)) = P.proj p θ (m 0) from
    (P.laws hp hθ).proj_proj _]
  exact DP_proj hp hθ T _ (Fin.tail m)

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] hp hθ in
/-- A screen tensor only sees the projections of its slots. -/
theorem screen_congr {T : (ℝ × E) [×r]→L[ℝ] ℝ} (hT : AngularGeometry.pull (P.proj p θ) T = T)
    {m m' : Fin r → ℝ × E} (h : ∀ i, P.proj p θ (m i) = P.proj p θ (m' i)) : T m = T m' := by
  rw [← hT,pull_apply,pull_apply,funext h]

theorem screen_update {T : (ℝ × E) [×r]→L[ℝ] ℝ} (hT : AngularGeometry.pull (P.proj p θ) T = T)
    (m : Fin r → ℝ × E) (i : Fin r) {X Y : ℝ × E} (h : P.proj p θ X = P.proj p θ Y) :
    T (update (fun i => P.proj p θ (m i)) i X) = T (update m i Y) := by
  refine screen_congr hT fun j => ?_
  by_cases hj : j = i
  · subst hj
    simpa using h
  · simp only [Function.update_of_ne hj]
    exact (P.laws hp hθ).proj_proj _

/-- `([D_Z,d_P]F)_a = -(K_Z)_{aj}D_{e_j}F - ∑_i F(…,J_{Z,a}·,…)_i`. -/
theorem radialCommutator_apply (hv : D.Vacuum) (hF : P.ScreenField F)
    (m : Fin (r+1) → ℝ × E) : radialCommutator P F p θ m =
      -P.DP θ (fun p => F p θ) p (D.sharp p (KZ P p θ (m 0))) (Fin.tail m) -
        ∑ i, F p θ (update (Fin.tail m) i (JZ P p θ (m 0) (m i.succ))) := by
  have hL := P.laws hp hθ
  have hh (X : ℝ × E) : P.proj p θ (P.proj p θ X) = P.proj p θ X := hL.proj_proj X
  have hψ : chartAt G θ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A := chart_mem_maximalAtlas θ
  have hT := hF.screen p hp θ hθ
  have hc : (fun i => P.proj p θ (m i)) =
      (Fin.cons (P.proj p θ (m 0)) (fun i => P.proj p θ (Fin.tail m i)) : Fin (r+1) → ℝ × E) := by
    funext i
    refine Fin.cases rfl (fun j => rfl) i
  have h := commutator_field hp hθ hF (comp_radial hψ (preferred_angle hθ)) (hh (m 0))
    (fun i => hh (Fin.tail m i))
  rw [← hc] at h
  have hK : KZ P p θ (P.proj p θ (m 0)) = KZ P p θ (m 0) :=
    ContinuousLinearMap.ext fun Y => congrArg (P.b p θ * ·) (hL.theta_proj_left (m 0) Y)
  have h₁ := radial_shift hp hθ (hh (m 0))
  rw [normalMap] at h₁
  change P.DP θ _ p _ m - P.nabla θ _ p m = _
  rw [← DP_proj hp hθ (P.nabla θ fun p => F p θ),← nabla_proj hp hθ,h,h₁,hK,
    DP_proj hp hθ (fun p => F p θ) _ (Fin.tail m)]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  refine screen_update hp hθ hT (Fin.tail m) i ?_
  have hi : P.proj p θ (Fin.tail m i) = P.proj p θ (m i.succ) := rfl
  have hadj (X H : ℝ × E) : P.proj p θ ((P.jet p θ).adj X H) = (P.jet p θ).adj X H := by
    change (P.jet p θ).proj _ = _
    rw [Jet.adj_apply,map_sub,map_smul,map_smul,hL.proj_proj,hL.proj_proj]
  rw [JZ_mem hp hθ,JZ_congr hp hθ (hh (m 0)).symm (hh (m i.succ)).symm,map_add,
    curvature_radial hp hθ hv (hh _) (hh _),map_sub,hadj,hadj,hi,JZ,hh]
  change _ = (P.jet p θ).skew (rZ P p θ) (radial P θ p) (P.proj p θ (m 0)) (P.proj p θ (m i.succ))
  have hr : (rZ P p θ).comp (P.proj p θ) = rZ P p θ :=
    ContinuousLinearMap.ext fun X => rZ_proj hp hθ X
  rw [Jet.skew_apply]
  change _ = rZ P p θ (P.proj p θ (P.proj p θ (m i.succ))) • P.proj p θ (P.proj p θ (m 0)) -
    D.metric p (P.proj p θ (P.proj p θ (m 0))) (P.proj p θ (P.proj p θ (m i.succ))) •
      D.sharp p ((rZ P p θ).comp (P.proj p θ)) + _
  rw [hh,hh,hr]

variable (ϑ : TangentSpace 𝓘(ℝ,G) θ)

/-- `([D_ω,d_P]F)_{aj} = -A_a(D_N F)_j + ∑_i (A_{j_i}F(…,Θ(e_a)♯,…)_i - Θ_{aj_i}F(…,A,…)_i)`. -/
theorem angularCommutator_apply (hF : P.ScreenField F) (m : Fin (r+1) → ℝ × E) :
    angularCommutator P F p θ ϑ m =
      -(D.metric p (m 0) (P.W p θ ϑ) *
        P.DP θ (fun p => F p θ) p (P.N p θ) (Fin.tail m)) +
        ∑ i : Fin r, (D.metric p (m i.succ) (P.W p θ ϑ) *
            F p θ (update (Fin.tail m) i (D.sharp p ((P.jet p θ).theta (m 0)))) -
          (P.jet p θ).theta (m 0) (m i.succ) *
            F p θ (update (Fin.tail m) i (P.W p θ ϑ))) := by
  have hL := P.laws hp hθ
  have hh (X : ℝ × E) : P.proj p θ (P.proj p θ X) = P.proj p θ X := hL.proj_proj X
  have hT := hF.screen p hp θ hθ
  have hc : (fun i => P.proj p θ (m i)) =
      (Fin.cons (P.proj p θ (m 0)) (fun i => P.proj p θ (Fin.tail m i)) : Fin (r+1) → ℝ × E) := by
    funext i
    refine Fin.cases rfl (fun j => rfl) i
  have h := commutator_angle hp hθ ϑ hF (hh (m 0)) (fun i => hh (Fin.tail m i))
  rw [← hc] at h
  have hA (X : ℝ × E) : D.metric p (P.proj p θ X) (P.W p θ ϑ) = D.metric p X (P.W p θ ϑ) := by
    rw [proj_pair hp hθ,W_screen hp hθ ϑ]
  have hK : (P.jet p θ).theta (P.proj p θ (m 0)) = (P.jet p θ).theta (m 0) :=
    ContinuousLinearMap.ext fun Y => hL.theta_proj_left (m 0) Y
  change P.dang p _ θ ϑ m - P.nabla θ _ p m = _
  rw [← nabla_proj hp hθ,show P.dang p (fun θ' => P.nabla θ' (fun p' => F p' θ') p) θ ϑ m = _ from
    (pull_proj hp hθ _ m).symm]
  refine h.trans ?_
  rw [DP_proj hp hθ (fun p => F p θ) _ (Fin.tail m),hA,hK]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [hA,screen_update hp hθ hT (Fin.tail m) i rfl,screen_update hp hθ hT (Fin.tail m) i rfl,
    show (P.jet p θ).theta (m 0) (P.proj p θ (Fin.tail m i)) = _ from hL.theta_proj_right _ _]
  rfl

end Curvature.Optical.MassiveShear
