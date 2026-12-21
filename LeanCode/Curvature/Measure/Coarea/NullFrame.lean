import Curvature.Measure.Coarea.SpacetimeChart

/-!
# The null generator, screen splitting and radical

Lemma 30.21 (st:coarea:null-frame). Before imposing the eikonal
equation the null vector T+N is already orthogonal to the sections.
With the optical sign, its line gives the entire radical of the
hypersurface metric. All statements hold at included caps as well.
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

theorem L_T (p : M) : g p (h.L p) (h.T p) = -1 := by
  rw [L, map_add, add_apply, h.T_unit, h.metric.symm p (h.N p), h.N_perp, add_zero]

theorem N_screen {p : M} {x : TangentSpace I p} (hx : x ∈ (h.screen p).plane) :
    g p (h.N p) x = 0 := hx.2

theorem L_screen {p : M} {x : TangentSpace I p} (hx : x ∈ (h.screen p).plane) :
    g p (h.L p) x = 0 := by
  rw [L,map_add,add_apply,h.N_screen hx,add_zero]
  exact hx.1

theorem lapse_L_time (p : M) : mvfderiv I t p (h.n p • h.L p) = 1 := by
  rw [map_smul,smul_eq_mul,h.L_time,mul_inv_cancel₀ (h.n_pos p).ne']

theorem L_ne (p : M) : h.L p ≠ 0 := by
  intro he
  have H := h.L_time p
  rw [he,map_zero] at H
  exact (inv_pos.mpr (h.n_pos p)).ne H

theorem L_dual (ho : h.Optical) (p : M) (x : TangentSpace I p) :
    g p (h.L p) x = -h.b p * mvfderiv I u p x := by
  rw [← h.metric.toSmoothMetric.gradient_pairing, h.optical_gradient ho, map_smul,
    smul_apply, smul_eq_mul, ← mul_assoc,neg_mul_neg,mul_inv_cancel₀ (h.b_pos p).ne',one_mul]

theorem L_perp_iff (ho : h.Optical) (p : M) (x : TangentSpace I p) :
    g p (h.L p) x = 0 ↔ mvfderiv I u p x = 0 := by
  rw [h.L_dual ho]
  simp [(h.b_pos p).ne']

theorem L_kernel (ho : h.Optical) (p : M) :
    LinearMap.ker (h.metric.toSmoothMetric.flat p (h.L p)) =
      LinearMap.ker (mvfderiv I u p).toLinearMap := by
  ext x
  exact h.L_perp_iff ho _ _

theorem L_tangent (ho : h.Optical) (s : ℝ) (x : Sheet u s) :
    letI := (h.atlas s).charted
    LinearMap.range (mfderiv (𝓡∂ 3) I (Subtype.val : Sheet u s → M) x).toLinearMap =
      LinearMap.ker (h.metric.toSmoothMetric.flat x.val (h.L x.val)) := by
  letI := (h.atlas s).charted
  rw [h.sheet_tangent, h.L_kernel ho]

theorem tangent_generators (ho : h.Optical) (s : ℝ) (x : Sheet u s) :
    letI := (h.atlas s).charted
    let P := LinearMap.range (mfderiv (𝓡∂ 3) I (Subtype.val : Sheet u s → M) x).toLinearMap
    h.L x.val ∈ P ∧ h.n x.val • h.L x.val ∈ P := by
  letI := (h.atlas s).charted
  dsimp only
  rw [h.sheet_tangent]
  exact ⟨h.L_label ho _,Submodule.smul_mem _ _ (h.L_label ho _)⟩

theorem screen_part (ho : h.Optical) {p : M} {x : TangentSpace I p} (hx : mvfderiv I u p x = 0) :
    x - (h.n p * mvfderiv I t p x) • h.L p ∈ (h.screen p).plane := by
  rw [h.screen_iff, map_sub, map_smul, h.L_time, smul_eq_mul, map_sub, map_smul, hx,
    h.L_label ho,smul_zero,sub_zero,and_iff_left rfl,mul_comm (h.n p),mul_assoc,
    mul_inv_cancel₀ (h.n_pos p).ne',mul_one,sub_self]

theorem direct_sum (ho : h.Optical) (p : M) :
    LinearMap.ker (mvfderiv I u p).toLinearMap =
      Submodule.span ℝ ({h.L p} : Set _) ⊔ (h.screen p).plane ∧
    Disjoint (Submodule.span ℝ ({h.L p} : Set _)) (h.screen p).plane := by
  refine ⟨le_antisymm ?_ (sup_le (Submodule.span_le.mpr ?_) ?_),?_⟩
  · intro x hx
    refine Submodule.mem_sup.mpr ⟨_,Submodule.mem_span_singleton.mpr
      ⟨h.n p * mvfderiv I t p x,rfl⟩,_,h.screen_part ho hx,?_⟩
    exact add_sub_cancel _ _
  · rintro _ (rfl : _ = h.L p)
    exact h.L_label ho p
  · exact fun _ hx => ((h.screen_iff _ _).mp hx).2
  · apply disjoint_iff_inf_le.mpr
    intro x hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx.1
    have H := ((h.screen_iff _ _).mp hx.2).1
    rw [map_smul,h.L_time,smul_eq_mul] at H
    rw [(mul_eq_zero.mp H).resolve_right (inv_pos.mpr (h.n_pos p)).ne',zero_smul]
    exact Submodule.zero_mem _

/-- The radical on the image of the tangent inclusion, in ambient slots. -/
theorem radical (ho : h.Optical) (p : M) (x : TangentSpace I p) :
    (mvfderiv I u p x = 0 ∧ ∀ y, mvfderiv I u p y = 0 → g p x y = 0) ↔
      x ∈ Submodule.span ℝ ({h.L p} : Set _) := by
  constructor
  · rintro ⟨hx,H⟩
    let a := h.n p * mvfderiv I t p x
    let y := x - a • h.L p
    have hy : y ∈ (h.screen p).plane := h.screen_part ho hx
    have hd := (h.screen_iff p y).mp hy
    have he : g p y y = 0 := by
      change g p (x - a • h.L p) y = 0
      rw [map_sub (g p),sub_apply,map_smul (g p),smul_apply,H _ hd.2,h.L_screen hy,smul_zero,sub_zero]
    have hz : y = 0 := by
      by_contra hn
      exact (h.toTemporalSlab.spatial_positive hd.1 hn).ne' he
    exact Submodule.mem_span_singleton.mpr ⟨a,(sub_eq_zero.mp hz).symm⟩
  · intro hx
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    constructor
    · rw [map_smul,h.L_label ho,smul_zero]
    · intro w hw
      rw [map_smul,smul_apply,(h.L_perp_iff ho p w).mpr hw,smul_zero]

end Curvature.Coarea.NullSetting
