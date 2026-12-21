import Curvature.Bel.Causal.Vector

/-!
# Positivity of the current in one observer frame

Proposition 19.16 (`sc:bel:causal`), parts (b)–(c). The bounds retain
both endpoints of the causal cone and give the explicit factor 2a
for a future unit timelike direction.
-/

open Module
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Bel.TFrame
open DivCurl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ E] {g : BilinearField I M} {p : M}
    {o : TimeOrientation I g} {w : Orientation ℝ (TangentSpace I p) Slot}
    {T : TangentSpace I p} {b : Basis Slot ℝ (TangentSpace I p)}
    {F : Tensor (TangentSpace I p) 0 4} {X : TangentSpace I p}
    (h : TFrame o w T b) (hg : IsLorentzian I g)
    (hF : letI := tangent_finite I p
          IsWeyl (hg.flat p) F)
include h hF

theorem spatial_bound (hx : g p T X = 0) :
    letI := tangent_finite I p
    |value (Q (hg.flat p) w F) T T T X| ≤
      Real.sqrt (Observer.form (g p).toBilinForm T X X) *
        energy (WeylArray.E (entries b F)) (WeylArray.H (entries b F)) := by
  letI := tangent_finite I p
  have hr := h.space_sq hg X
  rw [hx] at hr
  rw [h.current hg hF,Observer.form_apply]
  simp only [ContinuousLinearMap.toBilinForm_apply,hg.symm p X T,hx,hr,neg_zero,mul_zero,
    zero_pow (by decide : 2 ≠ 0),zero_add,add_zero,zero_mul,Real.sqrt_sq (arrayNorm_nonneg _)]
  exact dot_flux _ _ _

theorem causal_bound (hx : FutureCausal o X) :
    letI := tangent_finite I p
    let a := -g p T X
    let r := arrayNorm (spatialCoords b X)
    let U := energy (WeylArray.E (entries b F)) (WeylArray.H (entries b F))
    let q := value (Q (hg.flat p) w F) T T T X
    r ≤ a ∧ 0 ≤ (a - r) * U ∧ (a - r) * U ≤ q ∧ q ≤ (a + r) * U := by
  letI := tangent_finite I p
  have ha : 0 < -g p T X := by rw [hg.symm]; exact neg_pos.mpr (hx.2 T h.future)
  have he : arrayNorm (spatialCoords b X) ≤ -g p T X := by
    apply le_of_sq_le_sq _ ha.le
    linarith only [h.space_sq hg X,hx.1.2]
  have hs := abs_le.mp (dot_flux (spatialCoords b X) (WeylArray.E (entries b F))
    (WeylArray.H (entries b F)))
  dsimp only
  rw [h.current hg hF]
  refine ⟨he,mul_nonneg (sub_nonneg.mpr he) (energy_nonneg _ _),?_,?_⟩
  · linarith only [hs.1]
  · linarith only [hs.2]

theorem unit_bound (hx : FutureUnit o X) :
    letI := tangent_finite I p
    let a := -g p T X
    let U := energy (WeylArray.E (entries b F)) (WeylArray.H (entries b F))
    let q := value (Q (hg.flat p) w F) T T T X
    (2*a)⁻¹ * U ≤ q ∧ q ≤ 2*a * U := by
  letI := tangent_finite I p
  let a := -g p T X
  let r := arrayNorm (spatialCoords b X)
  obtain ⟨ha,_,hc⟩ := h.future.comparison hg hx
  obtain ⟨he,_,hl,hu⟩ := h.causal_bound hg hF hc
  have hp : 0 < 2 * a := by unfold a; linarith only [ha]
  have hr : r ≤ a := he
  have hid : (a + r) * (a - r) = 1 := by
    unfold a r
    linarith only [h.space_sq hg X,hx.2]
  have hm : a + r ≤ 2 * a := by linarith only [hr]
  have hn : (2*a)⁻¹ ≤ a - r :=
    (inv_le_iff_one_le_mul₀ hp).mpr
      ((hid.symm.trans_le (mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hr))).trans_eq
        (mul_comm _ _))
  exact ⟨(mul_le_mul_of_nonneg_right hn (energy_nonneg _ _)).trans hl,
    hu.trans (mul_le_mul_of_nonneg_right hm (energy_nonneg _ _))⟩

end Curvature.Bel.TFrame
