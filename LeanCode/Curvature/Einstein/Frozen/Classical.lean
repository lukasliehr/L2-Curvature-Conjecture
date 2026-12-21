import Curvature.Einstein.Frozen.Partials

/-!
# Reduction of the classical frozen equation

The coordinate identity holds on arbitrary open charts. The wave
system specialization uses the designated within-time derivative,
including both time faces, and ordinary spatial derivatives.

See `st:einstein-a:frozen-system`.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Frozen
open Wave (Eucl Point dt dx RelOpen)

variable {q : ℕ}

theorem reduction_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {u : E → Eucl q} {p : E} (ho : IsOpen U) (hu : ContDiffOn ℝ ∞ u U)
    (hp : p ∈ U) (A : Fin 4 → E) {z : Mat 4} (hz : z.IsSymm) (F : Eucl q) :
    let V := fun x => jet (u x) (fun i => fderiv ℝ u x (A i))
    firstOrder z (V p) (fun i => fderiv ℝ V p (A i)) = source F ↔
      (∑ i, ∑ j, z⁻¹ i j • fderiv ℝ (fun x => fderiv ℝ u x (A j)) p (A i)) = F := by
  intro V
  have hd := (hu.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
  have he := ((hu.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).contDiffAt
    (ho.mem_nhds hp)).differentiableAt (by simp)
  have hev (j : Fin 4) := (ContinuousLinearMap.apply ℝ (Eucl q) (A j)).hasFDerivAt.comp p he.hasFDerivAt
  let D (i j : Fin 4) := fderiv ℝ (fun x => fderiv ℝ u x (A j)) p (A i)
  have he' (i j) : D i j = fderiv ℝ (fderiv ℝ u) p (A i) (A j) :=
    DFunLike.congr_fun (hev j).fderiv _
  have hD (j : Fin 3) : D 0 j.succ = D j.succ 0 := by
    rw [he',he']
    exact (hu.contDiffAt (ho.mem_nhds hp)).isSymmSndFDerivAt
      (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) _ _
  have h₀ := hev 0
  have h₁ := hasFDerivAt_pi.mpr (fun j : Fin 3 => hev j.succ)
  have hv := ((packL q).hasFDerivAt.comp p (hd.hasFDerivAt.prodMk (h₀.prodMk h₁))).fderiv
  have hv' (i) : fderiv ℝ V p (A i) = jet (fderiv ℝ u p (A i)) (D i) := by
    rw [show D i = _ from funext (he' i)]
    exact DFunLike.congr_fun hv (A i)
  simp_rw [hv']
  exact reduction_iff hz _ _ D hD F

variable {T : ℝ} {D : Set (Point 3)} {u : Point 3 → Eucl q} {p : Point 3}

def state (T : ℝ) (u : Point 3 → Eucl q) (p : Point 3) : State q :=
  jet (u p) (fun i => partialD T u i p)

def secondD (T : ℝ) (u : Point 3 → Eucl q) (p : Point 3) (i j : Fin 4) : Eucl q :=
  partialD T (partialD T u j) i p

def frozen (T : ℝ) (z : Point 3 → Mat 4) (u : Point 3 → Eucl q) (p : Point 3) : Eucl q :=
  contraction (z p) (secondD T u p)

theorem state_apply (T : ℝ) (u : Point 3 → Eucl q) (p : Point 3) :
    state T u p = pack (u p) (dt T u p) (fun j => dx u j p) := rfl

theorem state_smooth (hT : 0 < T) (hD : RelOpen T D) (hu : ContDiffOn ℝ ∞ u D) :
    ContDiffOn ℝ ∞ (state T u) D :=
  pack_smooth hu (partialD_smooth hT hD hu 0) (fun j : Fin 3 => partialD_smooth hT hD hu j.succ)

theorem state_deriv (hT : 0 < T) (hD : RelOpen T D) (hu : ContDiffOn ℝ ∞ u D)
    (i : Fin 4) (hp : p ∈ D) :
    partialD T (state T u) i p = jet (partialD T u i p) (secondD T u p i) :=
  partialD_pack hT hD hu (partialD_smooth hT hD hu 0)
    (fun j : Fin 3 => partialD_smooth hT hD hu j.succ) i hp

theorem frozen_iff (hT : 0 < T) (hD : RelOpen T D) (hu : ContDiffOn ℝ ∞ u D)
    {z : Point 3 → Mat 4} (hz : ∀ p ∈ D, (z p).IsSymm) (F : Point 3 → Eucl q) :
    (system q z).Solves T D (state T u) (source ∘ F) ↔ EqOn (frozen T z u) F D := by
  apply forall_congr' fun p => forall_congr' fun hp => ?_
  change firstOrder (z p) (state T u p) (fun i => partialD T (state T u) i p) =
    source (F p) ↔ frozen T z u p = F p
  simp_rw [fun i => state_deriv hT hD hu i hp]
  exact reduction_iff (hz p hp) _ _ _ (fun j => partialD_commute hT hD hu 0 j.succ hp) (F p)

end Curvature.Einstein.Frozen
