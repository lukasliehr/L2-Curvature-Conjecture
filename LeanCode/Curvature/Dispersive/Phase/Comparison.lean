import Curvature.Dispersive.Phase.Chart

/-!
# Comparison bounds for the optical map

Step 1 of `st:short-null:fixed:charts`. On a slice the differential of the optical map
`Q = (u,d_ωu)` sends `aN + Z`, with `Z ⊥ N`, to `(b⁻¹a, b⁻¹g(Z,d_ωN) - b⁻²a d_ωb)`. If `b`, `d_ωb`
and the angular Gram form are bounded with the constant K, then the squared lengths of a spatial
vector and of its image are comparable with the constant `9K⁶`.
-/

open Set Module Manifold
open scoped Manifold Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Dispersive

section Algebra

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {B : LinearMap.BilinForm ℝ X} {N : X}
    {W : Fin 2 → X} {K b a : ℝ} {d c : Fin 2 → ℝ}

/-- The two bounds in terms of the coordinates `y₀ = b⁻¹B(N,x)`, `yᵢ = b⁻¹B(Wᵢ,x) - b⁻²dᵢB(N,x)`. -/
theorem rows_comparison (hs : ∀ x y, B x y = B y x) (hN : B N N = 1)
    (hW : ∀ i, B N (W i) = 0) (hK : 1 ≤ K) (hb : 0 < b) (h₁ : b⁻¹ ≤ K) (h₂ : b ≤ K)
    (hd : ∑ i, d i^2 ≤ K^2)
    (hG : ∀ c : Fin 2 → ℝ, K⁻¹ * ∑ i, c i^2 ≤ B (∑ i, c i • W i) (∑ i, c i • W i) ∧
      B (∑ i, c i • W i) (∑ i, c i • W i) ≤ K * ∑ i, c i^2) {x : X}
    (hx : x = a • N + ∑ i, c i • W i) :
    ∑ i, B (GramMatrix.rows b d N W i) x^2 ≤ 9*K^6 * B x x ∧
      B x x ≤ 9*K^6 * ∑ i, B (GramMatrix.rows b d N W i) x^2 := by
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  set Z := ∑ i, c i • W i with hZ
  set q := B Z Z with hq
  let s (i : Fin 2) := B (W i) Z
  have hNZ : B N Z = 0 := by
    rw [hZ,map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul,hW,smul_zero]
  have hWN (i) : B (W i) N = 0 := (hs _ _).trans (hW i)
  have hxx : B x x = a^2 + q := by
    rw [hx]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,hN,hNZ,hs Z N,smul_eq_mul]
    ring
  have hNx : B N x = a := by
    rw [hx,map_add,map_smul,hN,hNZ,smul_eq_mul,mul_one,add_zero]
  have hWx (i) : B (W i) x = s i := by
    rw [hx,map_add,map_smul,hWN,smul_zero,zero_add]
  have hy₀ : B (GramMatrix.rows b d N W 0) x = b⁻¹ * a := by
    change B (b⁻¹ • N) x = _
    rw [map_smul,LinearMap.smul_apply,hNx,smul_eq_mul]
  have hy (i : Fin 2) : B (GramMatrix.rows b d N W i.succ) x = b⁻¹ * s i - b⁻¹^2 * d i * a := by
    change B (-(b⁻¹^2 * d i) • N + b⁻¹ • W i) x = _
    rw [map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      hNx,hWx,smul_eq_mul,smul_eq_mul]
    ring
  have hp (e : Fin 2 → ℝ) : 0 ≤ B (∑ i, e i • W i) (∑ i, e i • W i) :=
    (mul_nonneg (inv_pos.mpr hK₀).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hG e).1
  have hq₀ : 0 ≤ q := hp c
  have hsum (e : Fin 2 → ℝ) : B (∑ i, e i • W i) Z = ∑ i, e i * s i := by
    rw [hs,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,hs Z]
  have hqs : q = ∑ i, c i * s i := hsum c
  set T := ∑ i, s i^2 with hT
  have hT₀ : 0 ≤ T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- the two bounds between `B(Z,Z)` and the pairings with the vectors `Wᵢ`
  have hT₁ : T ≤ K * q := by
    set Z' := ∑ i, s i • W i with hZ'
    have h' : B Z' Z = T :=
      (hsum s).trans (Finset.sum_congr rfl fun i _ => (sq _).symm)
    have h := hp fun i => s i - K * c i
    have hd : ∑ i, (s i - K * c i) • W i = Z' - K • Z := by
      rw [hZ',hZ,Finset.smul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [sub_smul,mul_smul]
    rw [hd] at h
    have he : B (Z' - K • Z) (Z' - K • Z) = B Z' Z' - 2 * K * T + K^2 * q := by
      simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,h',
        hs Z Z']
      ring
    have hu := (hG s).2
    rw [he] at h
    have hm : 0 ≤ K * (K * q - T) := by nlinarith
    linarith [nonneg_of_mul_nonneg_right hm hK₀]
  have hT₂ : q ≤ K * T := by
    have h : 0 ≤ ∑ i, (c i - K * s i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have he : ∑ i, (c i - K * s i)^2 = ∑ i, c i^2 - 2 * K * q + K^2 * T := by
      rw [hqs,hT,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hl := (inv_mul_le_iff₀ hK₀).mp (hG c).1
    rw [he] at h
    have hm : 0 ≤ K * (K * T - q) := by nlinarith
    linarith [nonneg_of_mul_nonneg_right hm hK₀]
  have hK₂ : K^2 ≤ K^6 := pow_le_pow_right₀ hK (by norm_num)
  have hK₃ : K^3 ≤ K^6 := pow_le_pow_right₀ hK (by norm_num)
  have hβ : b⁻¹^2 ≤ K^2 := pow_le_pow_left₀ (inv_pos.mpr hb).le h₁ 2
  have hβ₀ := sq_nonneg b⁻¹
  have ha₀ := sq_nonneg a
  rw [hxx]
  constructor
  · rw [Fin.sum_univ_succ,hy₀,Finset.sum_congr rfl fun i _ => by rw [hy i]]
    have hi : ∑ i, (b⁻¹ * s i - b⁻¹^2 * d i * a)^2 ≤
        2 * b⁻¹^2 * T + 2 * (b⁻¹^2)^2 * a^2 * ∑ i, d i^2 := by
      rw [hT,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [sq_nonneg (b⁻¹ * s i + b⁻¹^2 * d i * a)]
    have h₃ : b⁻¹^2 * T ≤ K^3 * q := by
      calc _ ≤ K^2 * (K * q) := mul_le_mul hβ hT₁ hT₀ (sq_nonneg _)
        _ = _ := by ring
    have h₄ : (b⁻¹^2)^2 * a^2 * ∑ i, d i^2 ≤ K^6 * a^2 := by
      calc _ ≤ (K^2)^2 * a^2 * K^2 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hβ₀ hβ 2) ha₀) hd
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = _ := by ring
    have h₅ : (b⁻¹ * a)^2 ≤ K^6 * a^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (hβ.trans hK₂) ha₀
    have h₆ : K^3 * q ≤ K^6 * q := mul_le_mul_of_nonneg_right hK₃ hq₀
    have h₇ : 0 ≤ K^6 * q := by positivity
    have h₈ : 0 ≤ K^6 * a^2 := by positivity
    nlinarith
  · set y := fun i => B (GramMatrix.rows b d N W i) x with hy'
    set Y := ∑ i, y i^2 with hY
    have hY' : Y = y 0^2 + ∑ i : Fin 2, y i.succ^2 := Fin.sum_univ_succ _
    have hY₁ : 0 ≤ ∑ i : Fin 2, y i.succ^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hY₀ : 0 ≤ Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have ha : a = b * y 0 := by
      change _ = b * B (GramMatrix.rows b d N W 0) x
      rw [hy₀,mul_inv_cancel_left₀ hb.ne']
    have hb₂ : b^2 ≤ K^2 := pow_le_pow_left₀ hb.le h₂ 2
    have hsi (i : Fin 2) : s i = b * y i.succ + d i * y 0 := by
      change _ = b * B (GramMatrix.rows b d N W i.succ) x +
        d i * B (GramMatrix.rows b d N W 0) x
      rw [hy,hy₀]
      field_simp
      ring
    have hS : T ≤ 2 * b^2 * ∑ i : Fin 2, y i.succ^2 + 2 * y 0^2 * ∑ i, d i^2 := by
      rw [hT,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hsi]
      nlinarith [sq_nonneg (b * y i.succ - d i * y 0)]
    have h₃ : b^2 * ∑ i : Fin 2, y i.succ^2 ≤ K^2 * ∑ i : Fin 2, y i.succ^2 :=
      mul_le_mul_of_nonneg_right hb₂ hY₁
    have h₄ : y 0^2 * ∑ i, d i^2 ≤ K^2 * y 0^2 := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)
    have h₅ : T ≤ 2 * K^2 * Y := by
      rw [hY']
      linarith
    have h₆ : q ≤ 2 * K^3 * Y := by
      refine hT₂.trans ((mul_le_mul_of_nonneg_left h₅ hK₀.le).trans_eq (by ring))
    have h₇ : a^2 ≤ K^2 * Y := by
      rw [ha,mul_pow]
      refine mul_le_mul hb₂ ?_ (sq_nonneg _) (sq_nonneg _)
      rw [hY']
      linarith
    have h₈ : K^2 * Y ≤ K^6 * Y := mul_le_mul_of_nonneg_right hK₂ hY₀
    have h₉ : K^3 * Y ≤ K^6 * Y := mul_le_mul_of_nonneg_right hK₃ hY₀
    have h₀ : 0 ≤ K^6 * Y := by positivity
    linarith

end Algebra

namespace PhaseFamily

open Angular (Sphere Space planeAt)

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} {o : DivCurl.TimeOrientation I g} {u : M × Sphere → ℝ}
    (h : PhaseFamily (V := V) I g J t P j o u) {p : M} {θ : Sphere} {K : ℝ}

/-- The Gram bounds in an orthonormal basis of the angular plane. -/
theorem gram_coordinates (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ))
    (hG : ∀ ζ : planeAt θ, K⁻¹ * ‖ζ‖^2 ≤ h.Gram p θ ζ ζ ∧ h.Gram p θ ζ ζ ≤ K * ‖ζ‖^2)
    (c : Fin 2 → ℝ) :
    K⁻¹ * ∑ i, c i^2 ≤ h.form p (∑ i, c i • h.dN p θ (e i)) (∑ i, c i • h.dN p θ (e i)) ∧
      h.form p (∑ i, c i • h.dN p θ (e i)) (∑ i, c i • h.dN p θ (e i)) ≤ K * ∑ i, c i^2 := by
  have h₁ : h.dN p θ (∑ i, c i • e i) = ∑ i, c i • h.dN p θ (e i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have h₂ : ‖∑ i, c i • e i‖^2 = ∑ i, c i^2 := by
    rw [← real_inner_self_eq_norm_sq,e.orthonormal.inner_sum c c Finset.univ]
    exact Finset.sum_congr rfl fun i _ => by simp [sq]
  have h₃ := hG (∑ i, c i • e i)
  rw [Gram,h₁,h₂] at h₃
  exact h₃

/-- A spatial vector is a combination of the unit normal and its angular derivatives. -/
theorem exists_rows (hK : 1 ≤ K) (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ))
    (hG : ∀ ζ : planeAt θ, K⁻¹ * ‖ζ‖^2 ≤ h.Gram p θ ζ ζ ∧ h.Gram p θ ζ ζ ≤ K * ‖ζ‖^2)
    {x : TangentSpace I p} (hx : mvfderiv I t p x = 0) :
    ∃ (a : ℝ) (c : Fin 2 → ℝ), x = a • h.N p θ + ∑ i, c i • h.dN p θ (e i) := by
  letI : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  let A : TangentSpace I p →ₗ[ℝ] ℝ := (mvfderiv I t p).toLinearMap
  let f : ℝ × (Fin 2 → ℝ) →ₗ[ℝ] TangentSpace I p :=
    (LinearMap.fst ℝ ℝ (Fin 2 → ℝ)).smulRight (h.N p θ) +
      ∑ i, ((LinearMap.proj i).comp (LinearMap.snd ℝ ℝ (Fin 2 → ℝ))).smulRight (h.dN p θ (e i))
  have hf (z) : f z = z.1 • h.N p θ + ∑ i, z.2 i • h.dN p θ (e i) := by simp [f]
  have hm (z) : f z ∈ LinearMap.ker A := by
    rw [LinearMap.mem_ker]
    change mvfderiv I t p (f z) = 0
    rw [hf,map_add,map_smul,h.N_tangent,smul_zero,zero_add,map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul,h.dN_tangent,smul_zero]
  have hi : Function.Injective (f.codRestrict _ hm) := by
    refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    have hz' : z.1 • h.N p θ + ∑ i, z.2 i • h.dN p θ (e i) = 0 :=
      (hf z).symm.trans (congrArg Subtype.val hz)
    have h₁ : z.1 = 0 := by
      have hc := congrArg (g p (h.N p θ)) hz'
      rw [map_add,map_smul,h.N_unit,map_sum,Finset.sum_eq_zero fun i _ => by
        rw [map_smul,h.N_dN,smul_zero],add_zero,map_zero,smul_eq_mul,mul_one] at hc
      exact hc
    rw [h₁,zero_smul,zero_add] at hz'
    have h₂ := (h.gram_coordinates e hG z.2).1
    rw [hz',map_zero] at h₂
    have h₃ : ∑ i, z.2 i^2 = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right h₂ (inv_pos.mpr hK₀)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine Prod.ext h₁ (funext fun i => ?_)
    exact pow_eq_zero_iff two_ne_zero |>.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h₃ i (Finset.mem_univ i))
  have hr : finrank ℝ (ℝ × (Fin 2 → ℝ)) = finrank ℝ (LinearMap.ker A) := by
    have hA : A ≠ 0 := fun h₀ => by
      have hc := DFunLike.congr_fun h₀ (h.T p)
      change mvfderiv I t p (normal I g t p) = 0 at hc
      rw [time_normal h.toTemporalSlab] at hc
      exact inv_ne_zero (h.lapse_pos p).ne' hc
    have hd := A.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (LinearMap.surjective hA),finrank_top,finrank_self] at hd
    have hE : finrank ℝ (TangentSpace I p) = 4 := h.dimension
    rw [hE] at hd
    rw [finrank_prod,finrank_self,finrank_pi,Fintype.card_fin]
    omega
  obtain ⟨z,hz⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hi
    ⟨x,LinearMap.mem_ker.mpr hx⟩
  exact ⟨z.1,z.2,((hf z).symm.trans (congrArg Subtype.val hz)).symm⟩

/-- Step 1 of `st:short-null:fixed:charts`. On spatial vectors the metric is comparable, with the
constant `9K⁶`, with the sum of the squares of the derivatives of the optical coordinates. -/
theorem coordinate_comparison (hK : 1 ≤ K) (hb : h.b p θ ∈ Icc K⁻¹ K) (hd : ‖h.db p θ‖ ≤ K)
    (hG : ∀ ζ : planeAt θ, K⁻¹ * ‖ζ‖^2 ≤ h.Gram p θ ζ ζ ∧ h.Gram p θ ζ ζ ≤ K * ‖ζ‖^2)
    (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) {x : TangentSpace I p}
    (hx : mvfderiv I t p x = 0) :
    ∑ i, mvfderiv I (h.coordinate θ e i) p x^2 ≤ 9*K^6 * g p x x ∧
      g p x x ≤ 9*K^6 * ∑ i, mvfderiv I (h.coordinate θ e i) p x^2 := by
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨a,c,hc⟩ := h.exists_rows hK e hG hx
  have hd' : ∑ i, h.db p θ (e i)^2 ≤ K^2 := by
    have h₁ : ∑ i, h.db p θ (e i)^2 = ‖h.db p θ‖^2 := by
      have h₂ := e.sum_sq_norm_inner_right
        ((InnerProductSpace.toDual ℝ (planeAt θ)).symm (h.db p θ))
      rw [LinearIsometryEquiv.norm_map] at h₂
      rw [← h₂]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_comm,InnerProductSpace.toDual_symm_apply,Real.norm_eq_abs,sq_abs]
    rw [h₁]
    exact pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _) hd 2
  have hm := rows_comparison (B := h.form p) (N := h.N p θ) (W := fun i => h.dN p θ (e i))
    (d := fun i => h.db p θ (e i)) (h.metric.symm p) (h.N_unit p θ) (fun i => h.N_dN p (e i)) hK
    (h.b_pos p θ) (inv_le_of_inv_le₀ hK₀ hb.1) hb.2 hd' (h.gram_coordinates e hG) hc
  have hs (i : Fin 3) : h.form p (GramMatrix.rows (h.b p θ) (fun i => h.db p θ (e i)) (h.N p θ)
      (fun i => h.dN p θ (e i)) i) x = mvfderiv I (h.coordinate θ e i) p x := by
    rw [← sliceGradient_pair h.toTemporalSlab _ hx]
    refine congrArg (fun y => g p y x) ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (h.grad_eq p θ).symm
    · exact (h.grad_label p (e i)).symm
  simp only [hs] at hm
  exact hm

end PhaseFamily

end Curvature.Dispersive
