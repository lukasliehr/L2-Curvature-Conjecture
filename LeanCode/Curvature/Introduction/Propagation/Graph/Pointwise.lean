import Curvature.Introduction.Propagation.Graph.Contraction
import Curvature.Introduction.Propagation.Graph.Pullback

/-!
# Pointwise estimate for an immersed observer

Apply the Cartesian estimate after transporting the basis by the
actual isomorphism of tangent spaces. The model normal can have
either time orientation.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature
open Harmonic (X)
open Registration.Scalar (Target)
open Sobolev (axis)
open Einstein (point)


open Temporal (Leaf inclusion)
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)

namespace Temporal.Space

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ} {J : Time.Domain}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Space I g J t)

variable {Y : M → Target} {U : Set M} {G : Target → Chart.Form Target} {V : Set Target}

omit [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
theorem observerQ_coordinate (s : J)
    (hU : IsOpen U) (hy : ContMDiffOn I D₄ ∞ Y U)
    (hG : Chart.IsMetricOn G V) (hm : MapsTo Y U V)
    (hi : ∀ p ∈ U, ∀ u v, g p u v = G (Y p) (mvfderiv I Y p u) (mvfderiv I Y p v))
    (p : Leaf J t s) (hp : p.val ∈ U)
    (ht : ‖mvfderiv I Y p.val (normal I g t p.val)‖ ≤ 2)
    (hinv : ‖(G (Y p.val)).inverse‖ ≤ 8) (j : ℕ) :
    h.observerQ s j p ≤ 64 ^ (4+j) * Propagation.coordinateSq G j (Y p.val) := by
  let L := mvfderiv I Y p.val
  let T := normal I g t p.val
  let B := G (Y p.val)
  obtain ⟨e,he⟩ := h.local_pullback_invertible (hi p.val hp)
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map e.symm.toLinearEquiv
  have hb (i : Fin 4) : L (b i) = axis i := by
    change mvfderiv I Y p.val _ = _
    rw [← he]
    simp [b,axis]
  let A := LinearMap.BilinForm.toMatrix b (Observer.form (g p.val).toBilinForm T)
  have hA (i k : Fin 4) :
      A i k = B (axis i) (axis k) + 2 * B (axis i) (L T) * B (axis k) (L T) := by
    rw [show A i k = _ from LinearMap.BilinForm.toMatrix_apply _ _ _ _,Observer.form_apply]
    change g p.val (b i) (b k) + 2 * g p.val (b i) T * g p.val (b k) T = _
    rw [hi _ hp,hi _ hp,hi _ hp,← hb i,← hb k]
  have hT : B (L T) (L T) = -1 := (hi _ hp T T).symm.trans (h.slab.unit p.val)
  have hbound := Propagation.observer_inverse_bound (hG.invertible _ (hm hp))
    (hG.symm _ (hm hp)) hT hinv ht hA
  let a := fun i : Fin (4+j) → Fin 4 => Chart.curvatureJet G j (Y p.val) (axis ∘ i)
  have hslot (i : Fin (4+j) → Fin 4) :
      h.slab.metric.jet j p.val (fun k => b (i k)) = a i := by
    rw [h.local_jet_pullback hU hy hG hm hi hp j]
    change Chart.curvatureJet G j (Y p.val) (fun k => L (b (i k))) = _
    simp_rw [hb]
    rfl
  rw [h.observerQ_contract s j p b]
  change (∑ i : Fin (4+j) → Fin 4, ∑ k : Fin (4+j) → Fin 4,
    h.slab.metric.jet j p.val (fun m => b (i m)) *
    h.slab.metric.jet j p.val (fun m => b (k m)) * ∏ m, A⁻¹ (i m) (k m)) ≤ _
  simp_rw [hslot]
  exact Propagation.contraction_bound a hbound

end Temporal.Space
end Curvature
