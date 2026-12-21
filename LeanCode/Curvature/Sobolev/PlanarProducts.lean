import Curvature.Sharp.Sobolev.Real

/-!
# Fractional embeddings on the plane

Corollary 4.34 (`st:fourier:planar-products`). The inclusion
uses the same physical representative as the order-zero map.
The norm estimate has the constant of the sharp plane inequality
for both scalar fields and finite-dimensional targets.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Sobolev.PlanarProducts
open Sharp.PlaneSobolev (p C C_pos two_lt_p embedding mem real_embedding real_mem)
variable {s : ℝ} {E : Type*} [NormedAddCommGroup E]

theorem exponent (hs : s ∈ Ioo (0:ℝ) 1) : 1 ≤ ENNReal.ofReal (p s) :=
  ENNReal.one_le_ofReal.mpr ((by norm_num : (1:ℝ) ≤ 2).trans (two_lt_p hs).le)

private theorem inclusion {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] [NormedSpace 𝕜 E] {q : ℝ≥0∞} [Fact (1 ≤ q)] {B : ℝ}
    (L : V →L[𝕜] L2Class 2 E) (hj : Function.Injective L)
    (hm : ∀ x, MemLp ⇑(L x) q volume) (hB : 0 ≤ B)
    (hb : ∀ x, eLpNorm ⇑(L x) q volume ≤ ENNReal.ofReal B * ‖x‖ₑ) :
    ∃ A : V →L[𝕜] Lp E q (volume : Measure (Domain 2)),
      Function.Injective A ∧ ‖A‖ ≤ B ∧ ∀ x, ⇑(A x) =ᵐ[volume] ⇑(L x) := by
  let A (x) := (hm x).toLp (L x)
  have he (x) : ⇑(A x) =ᵐ[volume] ⇑(L x) := (hm x).coeFn_toLp
  let T : V →ₗ[𝕜] Lp E q (volume : Measure (Domain 2)) := {
    toFun := A
    map_add' x y := by
      apply Lp.ext
      refine (he _).trans ?_
      rw [map_add]
      exact (Lp.coeFn_add _ _).trans (((he x).add (he y)).symm.trans (Lp.coeFn_add _ _).symm)
    map_smul' c x := by
      apply Lp.ext
      refine (he _).trans ?_
      rw [map_smul,RingHom.id_apply]
      exact (Lp.coeFn_smul _ _).trans (((he x).const_smul c).symm.trans (Lp.coeFn_smul _ _).symm) }
  have hn (x) : ‖T x‖ ≤ B * ‖x‖ := by
    change ‖A x‖ ≤ _
    rw [Lp.norm_def,eLpNorm_congr_ae (he x)]
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hB,toReal_enorm] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top) (hb x)
  refine ⟨T.mkContinuous B hn,?_,T.mkContinuous_norm_le hB hn,he⟩
  intro x y h
  change A x = A y at h
  exact hj (Lp.ext ((he x).symm.trans (h.symm ▸ he y)))

theorem complex [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (hs : s ∈ Ioo (0:ℝ) 1) :
    letI : CompleteSpace E := FiniteDimensional.complete ℂ E
    letI : Fact (1 ≤ ENNReal.ofReal (p s)) := ⟨exponent hs⟩
    ∃ A : Hs s 2 E →L[ℂ] Lp E (ENNReal.ofReal (p s)) (volume : Measure (Domain 2)),
      Function.Injective A ∧ ‖A‖ ≤ C s ∧
      ∀ f, ⇑(A f) =ᵐ[volume] ⇑(Hs.physical hs.1.le f) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  letI : Fact (1 ≤ ENNReal.ofReal (p s)) := ⟨exponent hs⟩
  exact inclusion (Hs.physical hs.1.le) (Hs.physical_injective _) (mem hs)
    (C_pos hs).le (embedding hs)

theorem real [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hs : s ∈ Ioo (0:ℝ) 1) :
    letI : Fact (1 ≤ ENNReal.ofReal (p s)) := ⟨exponent hs⟩
    ∃ A : Hs.realSpace s 2 E →L[ℝ] Lp E (ENNReal.ofReal (p s)) (volume : Measure (Domain 2)),
      Function.Injective A ∧ ‖A‖ ≤ C s ∧
      ∀ f, ⇑(A f) =ᵐ[volume] ⇑(Hs.realPhysical hs.1.le f) := by
  letI : Fact (1 ≤ ENNReal.ofReal (p s)) := ⟨exponent hs⟩
  exact inclusion (Hs.realPhysical hs.1.le) (Hs.realPhysical_injective _) (real_mem hs)
    (C_pos hs).le (real_embedding hs)

end Curvature.Sobolev.PlanarProducts
