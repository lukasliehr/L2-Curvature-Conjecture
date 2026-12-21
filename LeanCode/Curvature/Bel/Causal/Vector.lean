import Curvature.Bel.Causal.Flux
import Curvature.Bel.Algebra

/-!
# Observer components of the current

Proposition 19.16 (`sc:bel:causal`), part (b). The three spatial
coordinates of any vector are exactly those of its projection to
the orthogonal hyperplane of the observer.
-/

open Module
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Bel

open DivCurl

def spatialCoords {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Basis Slot ℝ V) (X : V) (i : Spatial) : ℝ := b.repr X i.succ

namespace TFrame

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ E] {g : BilinearField I M} {p : M}
    {o : TimeOrientation I g} {w : Orientation ℝ (TangentSpace I p) Slot}
    {T : TangentSpace I p} {b : Basis Slot ℝ (TangentSpace I p)}
    {F : Tensor (TangentSpace I p) 0 4}

theorem time_coordinate (h : TFrame o w T b) (hg : IsLorentzian I g) (X : TangentSpace I p) :
    b.repr X 0 = -g p T X := by
  rw [← h.frame.ortho.coord,Observer.form_apply,h.head]
  simp only [ContinuousLinearMap.toBilinForm_apply,h.future.2,hg.symm p X T]
  ring

omit [FiniteDimensional ℝ E] in
theorem space_coordinate (h : TFrame o w T b) (X : TangentSpace I p) (i : Spatial) :
    spatialCoords b X i = g p X (b i.succ) := by
  rw [spatialCoords,← h.frame.ortho.coord,Observer.form_apply,h.frame i.succ 0,
    if_neg (Fin.succ_ne_zero i),mul_zero,add_zero]
  rfl

theorem space_sq (h : TFrame o w T b) (hg : IsLorentzian I g) (X : TangentSpace I p) :
    g p X X = -(-g p T X)^2 + arrayNorm (spatialCoords b X)^2 := by
  have he := h.frame.ortho.squared X
  rw [Observer.form_apply,h.head,WeylArray.sum_slots,h.time_coordinate hg] at he
  simp only [ContinuousLinearMap.toBilinForm_apply,hg.symm p X T] at he
  simp only [arrayNorm_sq,spatialCoords]
  linarith only [he]

theorem projection (h : TFrame o w T b) (hg : IsLorentzian I g) (X : TangentSpace I p) :
    let a := -g p T X
    let v := X - a • T
    g p T v = 0 ∧ (∀ i : Spatial, g p v (b i.succ) = spatialCoords b X i) ∧
      Real.sqrt (g p v v) = arrayNorm (spatialCoords b X) := by
  let a := -g p T X
  let v := X - a • T
  have hv : g p T v = 0 := by
    unfold v a
    rw [map_sub,map_smul,h.future.2,smul_eq_mul]
    ring
  have he (i : Spatial) : g p v (b i.succ) = spatialCoords b X i := by
    have hz : g p T (b i.succ) = 0 := by
      rw [← h.head]
      exact (h.frame 0 i.succ).trans (if_neg (Ne.symm (Fin.succ_ne_zero i)))
    change g p (X - a • T) (b i.succ) = _
    rw [map_sub (g p),map_smul (g p),sub_apply,smul_apply,hz,smul_zero,sub_zero,h.space_coordinate]
  have hc : spatialCoords b v = spatialCoords b X :=
    funext fun i => (h.space_coordinate v i).trans (he i)
  refine ⟨hv,he,?_⟩
  change Real.sqrt (g p v v) = _
  rw [h.space_sq hg,hv,hc,neg_zero,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_add,
    Real.sqrt_sq (arrayNorm_nonneg _)]

theorem current (h : TFrame o w T b) (hg : IsLorentzian I g)
    (hF : letI := tangent_finite I p
          IsWeyl (hg.flat p) F) (X : TangentSpace I p) :
    letI := tangent_finite I p
    let A := WeylArray.E (entries b F)
    let D := WeylArray.H (entries b F)
    value (Q (hg.flat p) w F) T T T X =
      -g p T X * energy A D + ∑ i, spatialCoords b X i * flux A D i := by
  letI := tangent_finite I p
  let R := Q (hg.flat p) w F
  have hb : Observer.LorentzFrame (hg.flat p).toLinearMap b 0 := h.frame
  have hp := Q_pairs hF hb w
  have hc := Q_components hF hb h.positive
  rw [entries_leftDual hb h.positive,(IsWeyl.entries hF hb).dual_blocks.1] at hc
  let q := firstPair R T T T
  have hq (Z : TangentSpace I p) : q Z = value R T T T Z :=
    hp.exchange T Z T T
  have hu (j : Slot) : q (b j) = entries b R 0 0 0 j := by
    rw [hq,entries_apply,h.head]
  dsimp only
  rw [← hq]
  conv_lhs => rw [← b.sum_repr X]
  rw [map_sum,WeylArray.sum_slots,map_smul,smul_eq_mul,h.time_coordinate hg,hu]
  unfold R at *
  rw [hc.1]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul,smul_eq_mul,hu,hc.2.1]
  rfl

end TFrame
end Curvature.Bel
