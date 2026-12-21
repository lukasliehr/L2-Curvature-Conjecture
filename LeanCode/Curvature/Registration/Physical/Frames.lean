import Curvature.Registration.Physical.Basic
import Curvature.LinearAlgebra.Inertia

/-!
# Clock components and inertia in tangent frames

In a frame adapted to the unit clock normal the time component is the
lapse times the clock differential. The negative index is computed in
any basis, including bases of charts at either face.

See `st:registration:slab`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf inclusion)
local notation "S" => 𝓘(ℝ,X)

namespace Physical

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold 𝓘(ℝ,X) ∞ N]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M} {a b : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Physical I g J t F a b γ)


include h

theorem adapted (p : M) :
    ∃ (e : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I p)) (i : Fin (finrank ℝ E)),
      e i = normal I g t p ∧ Observer.LorentzFrame (g p).toBilinForm e i ∧
      ∀ v, mvfderiv I t p v = e.repr v i / lapse I g t p := by
  obtain ⟨e,he⟩ := h.space.slab.metric.frame p
  let i : Fin (finrank ℝ E) := ⟨0,h.space.slab.metric.dim.trans' (by decide : 1 ≤ 2)⟩
  obtain ⟨d,hd,hf⟩ := he.adapt (h.space.slab.metric.symm p) (h.space.slab.unit p)
  refine ⟨d,i,hd,hf,fun v => ?_⟩
  have hc := hf.ortho.coord v i
  rw [Observer.form_apply,hd] at hc
  change g p v (normal I g t p) + 2 * g p v (normal I g t p) *
    g p (normal I g t p) (normal I g t p) = d.repr v i at hc
  rw [h.space.slab.unit] at hc
  rw [h.clock_normal,h.space.slab.metric.symm p,← hc]
  ring

theorem causal_dt_ne (p : M) (v : TangentSpace I p) (hn : v ≠ 0) (hc : g p v v ≤ 0) :
    mvfderiv I t p v ≠ 0 := fun he => hc.not_gt (h.space.slab.spatial_positive he hn)

theorem frame_inertia (p : M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℝ (TangentSpace I p)) :
    let A := (g p).toBilinForm.toMatrix e
    A.IsSymm ∧ A.det ≠ 0 ∧ Symmetric.negativeIndex A = 1 ∧ Symmetric.positiveIndex A = 3 := by
  intro A
  letI := tangent_finite I p
  obtain ⟨d,i,_,hf,_⟩ := h.adapted p
  let w (j : Fin (finrank ℝ E)) : ℝ := if j = i then -1 else 1
  have hs : A.IsSymm := Matrix.IsSymm.ext fun _ _ => h.space.slab.metric.symm p _ _
  have hn := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero
    (B := (g p).toBilinForm) e).mp (h.space.slab.metric.fibre_nondegenerate p)
  let c := d.map e.equivFun
  have he (j k) : Matrix.toLinearMap₂' ℝ A (c j) (c k) =
      if j = k then w j else 0 := by
    rw [Matrix.toLinearMap₂'_apply', LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
    simp only [c,Basis.map_apply,LinearEquiv.symm_apply_apply]
    exact hf _ _
  have hsig := diagonal_signature he
  have hneg : {j | w j < 0} = {i} := by
    ext j
    by_cases hj : j = i <;> simp [w,hj]
  have hpos : {j | 0 < w j} = ({i} : Set (Fin (finrank ℝ E)))ᶜ := by
    ext j
    by_cases hj : j = i <;> simp [w,hj]
  rw [hneg,hpos,Set.ncard_singleton,Set.ncard_compl,Set.ncard_singleton,Nat.card_eq_fintype_card,Fintype.card_fin,
    h.space.slab.dimension] at hsig
  exact ⟨hs,hn,hsig⟩

theorem eigenvalue_counts (p : M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℝ (TangentSpace I p)) :
    let A := (g p).toBilinForm.toMatrix e
    let hs : A.IsSymm := (h.frame_inertia p e).1
    let eigen := (Matrix.isHermitian_iff_isSymm.mpr hs).eigenvalues
    {i | eigen i < 0}.ncard = 1 ∧ {i | 0 < eigen i}.ncard = 3 := by
  obtain ⟨hs,_,hn,hp⟩ := h.frame_inertia p e
  obtain ⟨he,hf⟩ := Symmetric.eigenvalue_counts hs
  exact ⟨hf.symm.trans hn,he.symm.trans hp⟩

end Physical
end Curvature.Registration
