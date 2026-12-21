import Curvature.Graph.Heights.Conjugation.Basic

/-!
# Linear coefficients on symmetric Hessians

The symmetric part is a continuous projection. Composing with
this projection lets a coefficient with the precise domain in
`st:fd030-3:heights` act on the ambient Hessian space.
-/

open Filter MeasureTheory Set TopologicalSpace IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold BoundedContinuousFunction Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Heights.Conjugation
open WaveAtlas (Layout Selection CollarParameters)
open Labels (Index)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 500000

set_option backward.isDefEq.respectTransparency false

def symmetric : Submodule ℝ Hess where
  carrier := {Q | ∀ a b, Q a b = Q b a}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro Q R hQ hR a b
    change Q a b + R a b = Q b a + R b a
    rw [hQ a b,hR a b]
  smul_mem' := by
    intro t Q hQ a b
    change t • Q a b = t • Q b a
    rw [hQ a b]

abbrev SymHess := ↥symmetric

scoped instance : NormedAddCommGroup SymHess :=
  Submodule.normedAddCommGroup (𝕜 := ℝ) (E := Hess) symmetric
scoped instance : NormedSpace ℝ SymHess :=
  Submodule.normedSpace (𝕜 := ℝ) (E := Hess) symmetric

scoped instance : NormedAddCommGroup (SymHess →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := SymHess) (F := ℝ)
scoped instance : NormedSpace ℝ (SymHess →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (E := SymHess) (F := ℝ)

private theorem finite_submodule (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] (K : Submodule ℝ G) : FiniteDimensional ℝ K := inferInstance

scoped instance : FiniteDimensional ℝ SymHess := finite_submodule Hess symmetric

def symmetrize : Hess →L[ℝ] SymHess :=
  ((2:ℝ)⁻¹ • (ContinuousLinearMap.id ℝ Hess +
    (ContinuousLinearMap.flipₗᵢ ℝ X X ℝ).toContinuousLinearMap)).codRestrict symmetric
      fun Q a b => by
        change (2:ℝ)⁻¹ • (Q a b + Q b a) = (2:ℝ)⁻¹ • (Q b a + Q a b)
        rw [add_comm]

theorem symmetrize_apply (Q : Hess) (a b : X) :
    (symmetrize Q).val a b = (2:ℝ)⁻¹ * (Q a b + Q b a) := rfl

theorem symmetrize_eq {Q : Hess} (hQ : ∀ a b, Q a b = Q b a) :
    symmetrize Q = ⟨Q,hQ⟩ := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  rw [symmetrize_apply,hQ a b]
  ring

def extend (A : First → SymHess →L[ℝ] ℝ) (r : First) : Hess →L[ℝ] ℝ :=
  (A r).comp symmetrize

theorem extend_apply (A : First → SymHess →L[ℝ] ℝ) (r : First) {Q : Hess}
    (hQ : ∀ a b, Q a b = Q b a) :
    extend A r Q = A r ⟨Q,hQ⟩ := by
  rw [extend,ContinuousLinearMap.comp_apply,symmetrize_eq hQ]

theorem extend_smooth {W : Set First} {A : First → SymHess →L[ℝ] ℝ}
    (hA : ContDiffOn ℝ ∞ A W) : ContDiffOn ℝ ∞ (extend A) W :=
  (contDiffOn_clm_apply (𝕜 := ℝ) (E := Hess) (F := ℝ) (s := W) (f := extend A)).mpr
    fun Q => (contDiffOn_clm_apply (𝕜 := ℝ) (E := SymHess) (F := ℝ) (s := W) (f := A)).mp hA
      (symmetrize Q)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {L : Layout Y p.r p.R p.N} {S : Selection p L}
    {i : Index S} (P : Ball S i)

theorem expression_symmetric (A : First → SymHess →L[ℝ] ℝ) (B : First → ℝ)
    (s : ℝ) (h x : X) (v : ℝ) (j : Slope) {Q : Hess} (hQ : ∀ a b, Q a b = Q b a) :
    let r := (P.move h x,s+v,row P h x j)
    expression P (extend A) B s h x v j Q =
      A r ⟨adjusted P h x j Q,adjusted_symmetric P h x j hQ⟩ + B r := by
  dsimp only [expression]
  rw [extend_apply A _ (adjusted_symmetric P h x j hQ)]

end Curvature.Graph.Heights.Conjugation
