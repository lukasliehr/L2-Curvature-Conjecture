import Curvature.Optical.AngularGeometry.SlabCurvature
import Curvature.Optical.AngularGeometry.SlabOrientation
import Curvature.Optical.AngularGeometry.Points
import Curvature.Bel.ObserverFrame

/-!
# The null curvature components of the optical family

For `st:fm114-1:geometry`. The fields `α`, `β`, `ρ` and `σ` are defined at every point and angle
by the curvature of the slab, the null pair `L`, `B` and the left dual for the chosen spacetime
orientation. Positive orthonormal frames `T,e₁,e₂,N` exist at every point and angle, and in such a
frame these are the null components of the oriented Weyl form.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Chart (Form Lin)
open Bel.Null (Index axis outgoing incoming)
open ClosedData (coords)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]

namespace NormalSlab

/-- The covariant curvature of the slab as a four-linear form. -/
def riem (D : NormalSlab J E M) (p : ℝ × M) : (ℝ × E) [×4]→L[ℝ] ℝ :=
  Chart.prependSlot (E := ℝ × E) (F := Lin (ℝ × E) (Lin (ℝ × E) (ℝ × E))) 3
    (Chart.prependSlot (E := ℝ × E) (F := Lin (ℝ × E) (ℝ × E)) 2
      (Chart.lowerEnd (D.metric p))) (D.Rop p)

/-- The curvature as a covariant tensor, in the slot order `(X,Y,Z,U) ↦ g(R(X,Y)U,Z)`. -/
def curv (D : NormalSlab J E M) (p : ℝ × M) : Tensor (ℝ × E) 0 4 :=
  NullCurvature.tensorOf (D.riem p)

theorem value_curv (D : NormalSlab J E M) (p : ℝ × M) (X Y Z U : ℝ × E) :
    Bel.value (D.curv p) X Y Z U = D.four p X Y Z U := NullCurvature.value_tensorOf _ _ _ _ _

end NormalSlab

namespace PositivePhase

open NormalSlab

section Definitions

variable {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O)

/-- The curvature `α(X,Y) = R(L,X,L,Y)`, extended by projection. -/
def alpha (p : ℝ × M) (θ : A) : Form (ℝ × E) :=
  ((ContinuousLinearMap.compL ℝ (ℝ × E) (ℝ × E) ℝ ((D.metric p).flip (P.L p θ))).comp
    (D.Rop p (P.L p θ))).bilinearComp (P.proj p θ) (P.proj p θ)

/-- The curvature `β(X) = ½R(X,L,B,L)`, extended by projection. -/
def beta (p : ℝ × M) (θ : A) : (ℝ × E) →L[ℝ] ℝ :=
  (1/2 : ℝ) • (((D.metric p).flip (P.B p θ)).comp
    (((D.Rop p).flip (P.L p θ)).flip (P.L p θ))).comp (P.proj p θ)

/-- The curvature `ρ = ¼R(B,L,B,L)`. -/
def rho (p : ℝ × M) (θ : A) : ℝ :=
  (1/4) * D.four p (P.B p θ) (P.L p θ) (P.B p θ) (P.L p θ)

/-- The curvature `σ = ¼(⋆R)(B,L,B,L)`, for the orientation of the slab. -/
def sigma (o : D.Oriented) (p : ℝ × M) (θ : A) : ℝ :=
  (1/4) * Bel.value (Bel.leftDual (D.flat p) (o.fibre p) (D.curv p)) (P.B p θ) (P.L p θ)
    (P.B p θ) (P.L p θ)

/-- The rotated covector `X ↦ vol(T,N,X,W)`, with components `ε_{AJ}W_J`. -/
def rotated (o : D.Oriented) (p : ℝ × M) (θ : A) (W : ℝ × E) : (ℝ × E) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((D.volume o p).toMultilinearMap.toLinearMap ![D.T p,P.N p θ,0,W] (2 : Slot))

/-- A positive orthonormal frame `T,e₁,e₂,N`, with `vol(T,N,e₁,e₂) = 1`. -/
structure Frame (o : Orientation ℝ (ℝ × E) Slot) (p : ℝ × M) (θ : A)
    (b : Basis Slot ℝ (ℝ × E)) : Prop where
  pair : ∀ i j, D.metric p (b i) (b j) = if i = j then (if i = 0 then -1 else 1) else 0
  time : b 0 = D.T p
  normal : b 3 = P.N p θ
  positive : Bel.volume (D.flat p) o ![D.T p,P.N p θ,b 1,b 2] = 1

theorem alpha_apply (p : ℝ × M) (θ : A) (X Y : ℝ × E) : P.alpha p θ X Y =
    D.four p (P.L p θ) (P.proj p θ X) (P.L p θ) (P.proj p θ Y) := rfl

theorem beta_apply (p : ℝ × M) (θ : A) (X : ℝ × E) : P.beta p θ X =
    (1/2) * D.four p (P.proj p θ X) (P.L p θ) (P.B p θ) (P.L p θ) := rfl

theorem rotated_apply (o : D.Oriented) (p : ℝ × M) (θ : A) (W X : ℝ × E) :
    P.rotated o p θ W X = D.volume o p ![D.T p,P.N p θ,X,W] := by
  change (D.volume o p) (Function.update ![D.T p,P.N p θ,0,W] (2 : Slot) X) = _
  congr 1
  funext i
  fin_cases i <;> rfl

end Definitions

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A]
    {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O} {p : ℝ × M} {θ : A}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem complete_model : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] complete_model

/-! ### Evaluation in the preferred charts -/

section Evaluation

variable (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
include hp hθ

omit hp hθ in
theorem Rop_at : D.Rop p = (P.optical p θ).Rop (P.point p θ).1 := rfl

theorem curv_at : D.curv p = (P.optical p θ).curv (P.point p θ).1 := by
  rw [NormalSlab.curv,NormalSlab.riem,metric_at (P := P) hp hθ]
  rfl

theorem alpha_at : P.alpha p θ = (P.optical p θ).alpha (P.point p θ) := by
  rw [PositivePhase.alpha,metric_at (P := P) hp hθ,L_at hp hθ,proj_at hp hθ]
  rfl

theorem beta_at : P.beta p θ = (P.optical p θ).beta (P.point p θ) := by
  rw [PositivePhase.beta,metric_at (P := P) hp hθ,L_at hp hθ,B_at hp hθ,proj_at hp hθ]
  rfl

theorem rho_at : P.rho p θ = (P.optical p θ).rho (P.point p θ) := by
  rw [PositivePhase.rho,NormalSlab.four,metric_at (P := P) hp hθ,L_at hp hθ,B_at hp hθ]
  rfl

theorem sigma_at (o : D.Oriented) : P.sigma o p θ =
    (P.optical p θ).sigma (D.flat p) (o.fibre p) (P.point p θ) := by
  rw [PositivePhase.sigma,curv_at (P := P) hp hθ,L_at hp hθ,B_at hp hθ]
  rfl

theorem rotated_at (o : D.Oriented) (W : ℝ × E) : P.rotated o p θ W =
    (P.optical p θ).rotated (D.flat p) (o.fibre p) (P.point p θ) W := by
  rw [PositivePhase.rotated,T_at (P := P) hp hθ,N_at hp hθ]
  rfl

theorem Frame.at {o : Orientation ℝ (ℝ × E) Slot} {b : Basis Slot ℝ (ℝ × E)}
    (h : P.Frame o p θ b) : (P.optical p θ).Frame (P.point p θ) (D.flat p) o b where
  flat := by rw [flat_form hp,metric_at (P := P) hp hθ]
  frame i j := by
    rw [flat_form hp]
    exact h.pair i j
  time := h.time.trans (T_at (P := P) hp hθ)
  normal := h.normal.trans (N_at hp hθ)
  positive := by
    rw [h.time,h.normal]
    exact h.positive

/-- Every point and angle has a positive orthonormal frame, for either orientation. -/
theorem exists_frame (o : Orientation ℝ (ℝ × E) Slot) : ∃ b, P.Frame o p θ b := by
  have hL := P.laws hp hθ
  have hn := (D.positive p.1 hp p.2).ne'
  have hs₀ : ∀ u v : E, (D.slice p).toBilinForm u v = (D.slice p).toBilinForm v u :=
    (D.riemannian p.1 hp).symm p.2
  have hp₀ : ∀ v : E, v ≠ 0 → 0 < (D.slice p).toBilinForm v v :=
    (D.riemannian p.1 hp).positive p.2
  obtain ⟨f,hf⟩ := exists_ortho_frame hs₀ hp₀ D.dimension
  let c : Basis Slot ℝ (ℝ × E) := NormalFoliation.OrientedVolume.timeFirst f
  let w : Slot → ℝˣ := Fin.cons (Units.mk0 (D.n p)⁻¹ (inv_ne_zero hn)) fun _ => 1
  let b₀ : Basis Slot ℝ (ℝ × E) := c.unitsSMul w
  have h0 : b₀ 0 = ((D.n p)⁻¹,(0:E)) := by
    simp [b₀,c,w,Basis.unitsSMul_apply,Units.smul_def]
  have hi (i : Fin 3) : b₀ i.succ = ((0:ℝ),f i) := by
    simp [b₀,c,w,Basis.unitsSMul_apply]
  have hb : Observer.LorentzFrame (D.flat p).toLinearMap b₀ 0 := by
    rw [flat_form hp]
    intro i j
    refine (D.metric_apply p (b₀ i) (b₀ j)).trans ?_
    change -(D.n p)^2 * (b₀ i).1 * (b₀ j).1 + D.slice p (b₀ i).2 (b₀ j).2 = _
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp only [h0,map_zero,add_zero,if_true]
      field_simp
    · simp [h0,hi,(Fin.succ_ne_zero j).symm]
    · simp [h0,hi]
    · have h : D.slice p (f i) (f j) = if i = j then 1 else 0 := hf i j
      simp [hi,h]
  have hs (X Y : ℝ × E) : (D.flat p).toLinearMap X Y = (D.flat p).toLinearMap Y X := by
    rw [flat_form hp]
    exact hL.symm X Y
  have hT : b₀ 0 = D.T p := h0
  obtain ⟨b₁,h₁,h₃,hb₁⟩ := Bel.adapt_normal hb hs (N := P.N p θ)
    (by rw [flat_form hp]; exact hL.NN) (by rw [flat_form hp,hT]; exact hL.TN)
  obtain ⟨b,h₁',h₃',hb₂,ho⟩ := Bel.orient_frame hb₁ o
  have hT' : b 0 = D.T p := h₁'.trans (h₁.trans hT)
  have hN' : b 3 = P.N p θ := h₃'.trans h₃
  refine ⟨b,fun i j => ?_,hT',hN',?_⟩
  · have h := hb₂ i j
    rwa [flat_form hp] at h
  · rw [← hT',← hN']
    exact (ScreenAlgebra.epsilon_eq hb₂ ho 0 1).trans rfl

end Evaluation

end PositivePhase
end Curvature.Optical.AngularGeometry
