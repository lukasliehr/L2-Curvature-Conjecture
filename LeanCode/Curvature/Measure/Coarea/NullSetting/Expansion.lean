import Curvature.Measure.Coarea.NullSetting.Section
import Curvature.Geometry.Optical.Trace

/-!
# The optical sign and expansion

Definition 30.19 (st:coarea:null-setting), part (O'). The two free
slots are ambient screen projections. This definition also applies at
a time face, with the original ambient connection in the first slot.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea.NullSetting

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u)

local notation "S" => 𝓘(ℝ,V)

variable [IsManifold I ∞ M]

theorem optical_iff : h.Optical ↔ ∀ p,
    g p (gradient I g u p) (gradient I g u p) = 0 ∧ mvfderiv I u p ≠ 0 ∧ 0 < h.Tu p := by
  constructor
  · intro H p
    have hp := H p
    refine ⟨?_,?_,hp.symm ▸ inv_pos.mpr (h.b_pos p)⟩
    · rw [(h.gradientGram p).2.2, hp, neg_add_cancel]
    · intro he
      have hz : h.Tu p = 0 := by rw [Tu, he]; rfl
      exact (inv_pos.mpr (h.b_pos p)).ne' (hp.symm.trans hz)
  · intro H p
    obtain ⟨hn,_,hp⟩ := H p
    have hq := (h.gradientGram p).2.2
    have hb := inv_pos.mpr (h.b_pos p)
    nlinarith

omit [IsManifold I ∞ M] in
theorem optical_b (ho : h.Optical) (p : M) : h.b p = (h.Tu p)⁻¹ := by
  rw [ho p,inv_inv]

theorem optical_gradient (ho : h.Optical) (p : M) :
    gradient I g u p = -(h.b p)⁻¹ • h.L p := by
  rw [h.gradient_u, ho p, L, N, smul_add, smul_smul, neg_mul_neg,
    inv_mul_cancel₀ (h.b_pos p).ne', one_smul]

theorem L_null (p : M) : g p (h.L p) (h.L p) = 0 := by
  simp only [L, map_add, add_apply, h.metric.symm p (h.N p) (h.T p), h.T_unit,
    h.N_unit, h.N_perp]
  ring

theorem L_time (p : M) : mvfderiv I t p (h.L p) = (h.n p)⁻¹ := by
  rw [L, map_add, h.T_time, h.N_tangent, add_zero]

theorem L_label (ho : h.Optical) (p : M) : mvfderiv I u p (h.L p) = 0 := by
  rw [L, map_add, h.N_label, ← ho p]
  exact add_neg_cancel _

def chi (p : M) : Tensor (TangentSpace I p) 0 2 :=
  letI := tangent_finite I p
  (h.screen p).projectForm 2 (Tensor.ofBilinear
    ((g p).comp (h.metric.toSmoothMetric.vectorDerivative h.L p)).toBilinForm)

def tau (p : M) : ℝ :=
  letI := tangent_finite I p
  (h.screen p).trace (h.chi p)

theorem chi_apply {p : M} {x y : TangentSpace I p}
    (hx : x ∈ (h.screen p).plane) (hy : y ∈ (h.screen p).plane) :
    letI := tangent_finite I p
    Curvature.Optical.bilinear (h.chi p) x y =
      g p (h.metric.toSmoothMetric.vectorDerivative h.L p x) y := by
  letI := tangent_finite I p
  rw [Curvature.Optical.bilinear_apply, chi, Curvature.Optical.Screen.value_projectForm,
    Curvature.Optical.value_bilinear, Function.comp_apply, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, (h.screen p).proj_eq hx, (h.screen p).proj_eq hy]
  rfl

theorem tau_sum (p : M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : Basis ι ℝ (h.screen p).plane} (he : Observer.OrthoFrame (h.screen p).gamma e) :
    h.tau p = ∑ i, g p (h.metric.toSmoothMetric.vectorDerivative h.L p (e i)) (e i) := by
  letI := tangent_finite I p
  rw [tau, (h.screen_valid p).trace_sum he]
  exact Finset.sum_congr rfl fun i _ => h.chi_apply (e i).property (e i).property

end Curvature.Coarea.NullSetting
