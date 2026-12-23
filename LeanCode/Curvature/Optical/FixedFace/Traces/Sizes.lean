import Curvature.Optical.FixedFace.Traces.Screen
import Curvature.Optical.FixedFace.Slots

/-!
# Magnitudes on an incoming face

Definition `st:fd109-3:face`. Screen tensors are measured with `γ_t`, full spatial tensors with
`h(t)`. In an orthonormal frame `(V,E₁,E₂)` of the slice the full lengths split as
`|k|² = |k_P|² + 2|κ|² + δ²` and `|∇log n|² = |κ-κ̄|² + (V log n)²`, and `|∇_V V| = |κ-ζ|`.
These identities pass to the caps. They are used for `st:a19-ordinary-incoming:estimates`.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.FixedFace.Traces

/-- The value of a linear form in an orthonormal basis. -/
theorem parseval {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ V) (g : LinearMap.BilinForm ℝ V)
    (hb : ∀ i j, g (b i) (b j) = if i = j then 1 else 0) (u : V) (l : V →ₗ[ℝ] ℝ) :
    l u = ∑ i, g u (b i) * l (b i) := by
  have hc (j : ι) : g u (b j) = b.repr u j := by
    conv_lhs => rw [← b.sum_repr u]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,hb,smul_eq_mul,mul_ite,
      mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  conv_lhs => rw [← b.sum_repr u]
  simp only [map_sum,map_smul,smul_eq_mul,hc]

/-- The square of the tensor length of a bilinear form is its square sum in an orthonormal
basis. -/
theorem bilinear_square {V ι : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [Fintype ι] [DecidableEq ι] {L : V ≃ₗ[ℝ] Dual ℝ V} (e : Basis ι ℝ V)
    (he : ∀ i j, L (e i) (e j) = if i = j then 1 else 0) (B : LinearMap.BilinForm ℝ V) :
    Tensor.metricNorm L (Tensor.ofBilinear B) ^ 2 = ∑ i, ∑ j, B (e i) (e j) ^ 2 := by
  rw [Tensor.metricNorm_ortho he,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,
    Fintype.sum_unique,← (finTwoArrowEquiv ι).symm.sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [PiLp.toLp_apply,Tensor.components_eq_evaluate,Tensor.ofBilinear_apply]
  rfl

namespace Face

open Sharp (X)
open Sharp.Frame (SlabField Smooth)
open RaySup (strip)
open ClosedData (times includeInterior)
open NormalFoliation (Data)
open Chart (Form)
open scoped Curvature.NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {K S : ℝ}
    {a : Data (E := E) (times 0 S) M} (H : Face K S a) {z : ℝ × X}

/-- A `γ_t`-orthonormal basis of label vectors. -/
theorem ortho (hz : z ∈ strip S) : ∃ b : Basis (Fin 2) ℝ X,
    ∀ i j, H.γ z (b i) (b j) = if i = j then 1 else 0 :=
  exists_ortho_frame (B := (H.γ z).toBilinForm) (H.gamma_symm hz)
    (fun _ hv => H.gamma_pos hz hv) finrank_euclideanSpace_fin

variable {b : Fin 2 → X}

theorem length_zero (f : ℝ × X → ℝ) (hz : z ∈ strip S) :
    H.plane.length (scalar f) z = |f z| := by
  obtain ⟨b,hb⟩ := H.ortho hz
  have hb' : ∀ i j, (H.plane.P z.1).g z.2 (b i) (b j) = if i = j then 1 else 0 := by
    intro i j
    rw [show (H.plane.P z.1).g z.2 = H.γ z from H.sections_eq hz.1 z.2,hb]
  have h : H.plane.length (scalar f) z ^ 2 = f z ^ 2 :=
    (length_basis (H := H.plane) _ hb').trans (by simp [form_scalar])
  exact (abs_of_nonneg (Real.sqrt_nonneg _)).symm.trans ((sq_eq_sq_iff_abs_eq_abs _ _).mp h)

theorem length_one (A : ℝ × X → X →L[ℝ] ℝ) (hz : z ∈ strip S)
    (hb : ∀ i j, H.γ z (b i) (b j) = if i = j then 1 else 0) :
    H.plane.length (covector A) z ^ 2 = ∑ i, A z (b i) ^ 2 := by
  have hb' : ∀ i j, (H.plane.P z.1).g z.2 (b i) (b j) = if i = j then 1 else 0 := by
    intro i j
    rw [show (H.plane.P z.1).g z.2 = H.γ z from H.sections_eq hz.1 z.2,hb]
  refine (length_basis (H := H.plane) _ hb').trans ?_
  rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [form_covector]; rfl

theorem length_two (B : ℝ × X → Form X) (hz : z ∈ strip S)
    (hb : ∀ i j, H.γ z (b i) (b j) = if i = j then 1 else 0) :
    H.plane.length (bilinear B) z ^ 2 = ∑ i, ∑ j, B z (b i) (b j) ^ 2 := by
  have hb' : ∀ i j, (H.plane.P z.1).g z.2 (b i) (b j) = if i = j then 1 else 0 := by
    intro i j
    rw [show (H.plane.P z.1).g z.2 = H.γ z from H.sections_eq hz.1 z.2,hb]
  refine (length_basis (H := H.plane) _ hb').trans ?_
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [form_bilinear]; rfl

theorem dual_sum (hz : z ∈ strip S) {b : Basis (Fin 2) ℝ X}
    (hb : ∀ i j, H.γ z (b i) (b j) = if i = j then 1 else 0) (A B : X →L[ℝ] ℝ) :
    H.dual z A B = ∑ i, A (b i) * B (b i) := by
  have h := parseval b (H.γ z).toBilinForm hb ((H.γ z).inverse B) A.toLinearMap
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  have := DFunLike.congr_fun ((H.gamma_invertible hz).self_apply_inverse B) (b i)
  change H.γ z ((H.γ z).inverse B) (b i) * A (b i) = _
  rw [this,mul_comm]

/-! ### The length of sums -/

theorem length_nonneg {r : ℕ} (F : SlabField 0 r) (z : ℝ × X) : 0 ≤ H.plane.length F z :=
  Real.sqrt_nonneg _

/-- The length of a combination of two tensors at one point. -/
theorem length_comb {r : ℕ} {F G Q : SlabField 0 r} {c d : ℝ} (hz : z ∈ strip S)
    (h : Q z = c • F z + d • G z) :
    H.plane.length Q z ≤ |c| * H.plane.length F z + |d| * H.plane.length G z := by
  obtain ⟨b,hb⟩ := H.ortho hz
  have hb' : ∀ i j, H.plane.flat z (b i) (b j) = if i = j then 1 else 0 := by
    intro i j
    change (H.plane.P z.1).g z.2 (b i) (b j) = _
    rw [show (H.plane.P z.1).g z.2 = H.γ z from H.sections_eq hz.1 z.2,hb]
  have e₁ := (Tensor.metricNorm_properties hb' (c • F z) (d • G z) 1).2.1
  have e₂ := (Tensor.metricNorm_properties hb' (F z) (F z) c).2.2
  have e₃ := (Tensor.metricNorm_properties hb' (G z) (G z) d).2.2
  rw [PlaneEnergy.length,h]
  exact e₁.trans (add_le_add e₂.le e₃.le)

theorem covector_comb {A B C : ℝ × X → X →L[ℝ] ℝ} {c d : ℝ} (h : C z = c • A z + d • B z) :
    covector C z = c • covector A z + d • covector B z := form_ext fun w => by
  rw [form_add,PlaneEnergy.form_smul,PlaneEnergy.form_smul,form_covector,form_covector,
    form_covector,h]
  rfl

theorem bilinear_comb {A B C : ℝ × X → Form X} {c d : ℝ} (h : C z = c • A z + d • B z) :
    bilinear C z = c • bilinear A z + d • bilinear B z := form_ext fun w => by
  rw [form_add,PlaneEnergy.form_smul,PlaneEnergy.form_smul,form_bilinear,form_bilinear,
    form_bilinear,h]
  rfl

/-! ### Orthonormal frames of the slice -/

/-- In the interior `Y` is the spatial part of `V`. -/
theorem V_space (hz : z ∈ openStrip S) : (H.optical.V (H.pt z) : ℝ × E).2 = H.Y z := by
  have hχ := chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) (H.x z)
  have hx := mem_chart_source E (H.x z)
  exact (Atlas.differential hχ hx).injective
    ((H.V_coords hχ hz hx).trans (H.Y_coords hχ (openStrip_sub hz) hx).symm)

/-- The frame `(Y,Z_{b₁},Z_{b₂})` is an orthonormal basis of the slice at every face point. -/
theorem slice_frame (hz : z ∈ strip S) {b : Basis (Fin 2) ℝ X}
    (hb : ∀ i j, H.γ z (b i) (b j) = if i = j then 1 else 0) :
    ∃ e : Basis (Option (Fin 2)) ℝ (TangentSpace 𝓘(ℝ,E) (H.x z)),
      e none = H.Y z ∧ (∀ i, e (some i) = spaceZ (E := E) H.x z (b i)) ∧
      ∀ i j, a.h z.1 (H.x z) (e i) (e j) = if i = j then 1 else 0 := by
  let f : Option (Fin 2) → TangentSpace 𝓘(ℝ,E) (H.x z) := fun o =>
    o.elim (H.Y z) fun i => spaceZ (E := E) H.x z (b i)
  have hf : ∀ i j, a.h z.1 (H.x z) (f i) (f j) = if i = j then 1 else 0 := by
    rintro (_ | i) (_ | j)
    · exact (H.gram hz 0 0).1
    · exact (H.gram hz (b j) 0).2.1
    · exact (H.gram hz (b i) 0).2.2.1
    · refine ((H.gram hz (b i) (b j)).2.2.2.trans (hb i j)).trans ?_
      simp only [Option.some.injEq]
  have hl : LinearIndependent ℝ f := by
    refine linearIndependent_iff'.mpr fun s c hc i hi => ?_
    have h := congrArg (fun y => a.h z.1 (H.x z) (f i) y) hc
    simpa [hf,hi] using h
  letI := tangent_finite 𝓘(ℝ,E) (H.x z)
  have hd : Fintype.card (Option (Fin 2)) = finrank ℝ (TangentSpace 𝓘(ℝ,E) (H.x z)) :=
    H.optical.dimension.symm
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hl hd,?_,fun i => ?_,fun i j => ?_⟩
  · simp [f]
  · simp [f]
  · simp only [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact hf i j

/-! ### Full slice lengths -/

/-- The length of the slice second form for `h(t)`, with its limits at the caps. -/
def kSize : ℝ × X → ℝ := closed S fun z =>
  letI := tangent_finite 𝓘(ℝ,E) (H.pt z).2
  Tensor.metricNorm ((a.riemannian (H.pt z).1 (H.pt z).1.property).flat (H.pt z).2)
    (Tensor.ofBilinear (a.second (H.pt z).1 (H.pt z).2).toBilinForm)

/-- The length of `a = ∇log n` for `h(t)`, with its limits at the caps. -/
def aSize : ℝ × X → ℝ := closed S fun z => √(a.h (H.pt z).1 (H.pt z).2
  (Phase.logGradient a (H.pt z)) (Phase.logGradient a (H.pt z)))

/-- The slice derivative `∇_V V`. -/
def nablaV (z : ℝ × X) : TangentSpace 𝓘(ℝ,E) (H.pt z).2 :=
  (a.riemannian (H.pt z).1 (H.pt z).1.property).toSmoothMetric.cov
    (H.optical.phase.leafN (H.pt z).1) (H.optical.phase.leafN (H.pt z).1) (H.pt z).2

/-- The length of `∇_V V` for `h(t)`, with its limits at the caps. -/
def vSize : ℝ × X → ℝ := closed S fun z =>
  √(a.h (H.pt z).1 (H.pt z).2 (H.nablaV z) (H.nablaV z))

private theorem second_values (hz : z ∈ openStrip S) (v w : X) :
    a.second (H.pt z).1 (H.x z) (H.Y z) (H.Y z) = H.read H.optical.delta z ∧
    a.second (H.pt z).1 (H.x z) (H.Y z) (spaceZ (E := E) H.x z v) =
      H.read₁ H.optical.kappa z v ∧
    a.second (H.pt z).1 (H.x z) (spaceZ (E := E) H.x z v) (H.Y z) =
      H.read₁ H.optical.kappa z v ∧
    a.second (H.pt z).1 (H.x z) (spaceZ (E := E) H.x z v) (spaceZ (E := E) H.x z w) =
      H.read₂ H.optical.kP z v w := by
  have hs (v : X) : (H.interior.Z z v : ℝ × E).2 = spaceZ (E := E) H.x z v :=
    congrArg Prod.snd (H.Z_space hz v)
  have h₂ : a.second (H.pt z).1 (H.x z) (H.Y z) (spaceZ (E := E) H.x z v) =
      H.read₁ H.optical.kappa z v := by
    rw [H.kappa_inner hz,H.pull₁_apply,← H.V_space hz,← hs]
    exact (H.optical.kappa_apply ⟨_,H.interior.mem hz v⟩).symm
  refine ⟨?_,h₂,(Phase.spatial_second_symm a (H.pt z).1 (H.x z) _ _).trans h₂,?_⟩
  · rw [H.delta_inner hz,H.optical.delta_eq,H.V_space hz]
    rfl
  · rw [H.kP_inner hz,H.pull₂_apply,← hs,← hs]
    exact (H.optical.kP_apply ⟨_,H.interior.mem hz v⟩ ⟨_,H.interior.mem hz w⟩).symm

private theorem kSize_inner (hz : z ∈ openStrip S) :
    letI := tangent_finite 𝓘(ℝ,E) (H.pt z).2
    Tensor.metricNorm ((a.riemannian (H.pt z).1 (H.pt z).1.property).flat (H.pt z).2)
      (Tensor.ofBilinear (a.second (H.pt z).1 (H.pt z).2).toBilinForm) =
    √(H.plane.length (bilinear (H.read₂ H.optical.kP)) z ^ 2 +
      2 * H.plane.length (covector (H.read₁ H.optical.kappa)) z ^ 2 +
      H.read H.optical.delta z ^ 2) := by
  letI := tangent_finite 𝓘(ℝ,E) (H.pt z).2
  have hc := openStrip_sub hz
  obtain ⟨b,hb⟩ := H.ortho hc
  obtain ⟨e,h₀,h₁,he⟩ := H.slice_frame hc hb
  have ho (i j) : (a.riemannian (H.pt z).1 (H.pt z).1.property).flat (H.pt z).2 (e i) (e j) =
      if i = j then 1 else 0 := by
    rw [← he i j,← H.pt_time hz]
    rfl
  refine (Real.sqrt_sq (Real.sqrt_nonneg _)).symm.trans (congrArg Real.sqrt ?_)
  let e' : Basis (Option (Fin 2)) ℝ (TangentSpace 𝓘(ℝ,E) (H.pt z).2) := e
  refine (bilinear_square e' ho (a.second (H.pt z).1 (H.pt z).2).toBilinForm).trans ?_
  change ∑ i, ∑ j, a.second (H.pt z).1 (H.x z) (e i) (e j) ^ 2 = _
  simp only [Fintype.sum_option,h₀,h₁]
  rw [H.length_two _ hc hb,H.length_one _ hc hb,(H.second_values hz 0 0).1]
  simp only [fun v => (H.second_values hz v 0).2.1,fun v => (H.second_values hz v 0).2.2.1,
    fun v w => (H.second_values hz v w).2.2.2]
  rw [Finset.sum_add_distrib]
  ring

private theorem length_cont₁ {F : ℝ × X → X →L[ℝ] ℝ} (hF : ContDiffOn ℝ ∞ F (strip S)) :
    ContinuousOn (H.plane.length (covector F)) (strip S) :=
  H.plane.length_continuous (covector_smooth hF)

/-- `|k|² = |k_P|² + 2|κ|² + δ²` on the face, including the caps. -/
theorem kSize_eq : EqOn H.kSize (fun z =>
    √(H.plane.length (bilinear (H.read₂ H.optical.kP)) z ^ 2 +
      2 * H.plane.length (covector (H.read₁ H.optical.kappa)) z ^ 2 +
      H.read H.optical.delta z ^ 2)) (strip S) :=
  closed_eqOn H.time.1 ((((H.plane.length_continuous (bilinear_smooth H.kP_smooth)).pow 2).add
    (((H.length_cont₁ H.kappa_smooth).pow 2).const_mul 2)).add
      (H.delta_smooth.continuousOn.pow 2)).sqrt fun _ => H.kSize_inner

private theorem aSize_inner (hz : z ∈ openStrip S) :
    √(a.h (H.pt z).1 (H.pt z).2 (Phase.logGradient a (H.pt z)) (Phase.logGradient a (H.pt z))) =
    √(H.plane.length (covector fun z => H.read₁ H.optical.kappa z -
      H.read₁ H.optical.kappaBar z) z ^ 2 + H.read H.optical.q z ^ 2) := by
  have hc := openStrip_sub hz
  obtain ⟨b,hb⟩ := H.ortho hc
  obtain ⟨e,h₀,h₁,he⟩ := H.slice_frame hc hb
  let u := Phase.logGradient a (H.pt z)
  have he' (i j) : a.h (H.pt z).1 (H.pt z).2 (e i) (e j) = if i = j then 1 else 0 := by
    rw [← he i j,← H.pt_time hz]
    rfl
  have hp := parseval e (a.h (H.pt z).1 (H.pt z).2).toBilinForm he' u
    (a.h (H.pt z).1 (H.pt z).2 u).toLinearMap
  have hq : a.h (H.pt z).1 (H.pt z).2 u (H.Y z) = H.read H.optical.q z := by
    rw [H.q_inner hz,H.optical.q_eq (H.pt_mem hz),H.V_space hz]
  have hv (v : X) : a.h (H.pt z).1 (H.pt z).2 u (spaceZ (E := E) H.x z v) =
      H.read₁ H.optical.kappa z v - H.read₁ H.optical.kappaBar z v := by
    have h := (H.optical.v_apply ⟨_,H.interior.mem hz v⟩).symm
    have hs : (H.interior.Z z v : ℝ × E).2 = spaceZ (E := E) H.x z v :=
      congrArg Prod.snd (H.Z_space hz v)
    rw [← hs]
    refine h.trans ?_
    rw [H.kappa_inner hz,H.kappaBar_inner hz]
    change H.pull₁ H.optical.v z v = _ - H.pull₁ (H.optical.kappa - H.optical.v) z v
    rw [H.pull₁_sub,sub_apply,sub_sub_cancel]
  refine congrArg Real.sqrt (hp.trans ?_)
  change ∑ i, a.h (H.pt z).1 (H.pt z).2 u (e i) * a.h (H.pt z).1 (H.pt z).2 u (e i) = _
  rw [Fintype.sum_option,h₀,hq,H.length_one _ hc hb,add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [h₁,hv,sub_apply,sq]
  · rw [sq]

/-- `|∇log n|² = |κ-κ̄|² + (V log n)²` on the face, including the caps. -/
theorem aSize_eq : EqOn H.aSize (fun z => √(H.plane.length (covector fun z =>
    H.read₁ H.optical.kappa z - H.read₁ H.optical.kappaBar z) z ^ 2 +
      H.read H.optical.q z ^ 2)) (strip S) :=
  closed_eqOn H.time.1 (((H.length_cont₁ (H.kappa_smooth.sub H.kappaBar_smooth)).pow 2).add
    (H.q_smooth.continuousOn.pow 2)).sqrt fun _ => H.aSize_inner

private theorem vSize_inner (hz : z ∈ openStrip S) :
    √(a.h (H.pt z).1 (H.pt z).2 (H.nablaV z) (H.nablaV z)) =
      H.plane.length (covector fun z => H.read₁ H.optical.kappa z -
        H.read₁ H.optical.zeta z) z := by
  have hc := openStrip_sub hz
  have hp := H.pt_mem hz
  obtain ⟨b,hb⟩ := H.ortho hc
  have hw : ((0:ℝ),H.nablaV z) = H.optical.screen.sharp (H.optical.kappa - H.optical.zeta)
      (H.pt z) := H.optical.leaf_derivative_V hp
  have h : a.h (H.pt z).1 (H.pt z).2 (H.nablaV z) (H.nablaV z) =
      a.metric (H.pt z) ((0:ℝ),H.nablaV z) ((0:ℝ),H.nablaV z) := by
    rw [a.metric_apply]
    simp only [mul_zero,zero_add]
  refine (congrArg Real.sqrt ((h.trans (congrArg (fun r => a.metric (H.pt z) r r) hw)).trans
    (H.optical.screen.pair_sharp_sharp hp _ _))).trans ?_
  rw [H.pair_pull hz,H.dual_sum hc hb,H.pull₁_sub]
  refine (congrArg Real.sqrt ?_).trans (Real.sqrt_sq (Real.sqrt_nonneg _))
  rw [H.length_one _ hc hb]
  exact Finset.sum_congr rfl fun i _ => by
    rw [H.kappa_inner hz,H.zeta_inner hz,sq]

/-- `|∇_V V| = |κ-ζ|` on the face, including the caps. -/
theorem vSize_eq : EqOn H.vSize (H.plane.length (covector fun z =>
    H.read₁ H.optical.kappa z - H.read₁ H.optical.zeta z)) (strip S) :=
  closed_eqOn H.time.1 (H.length_cont₁ (H.kappa_smooth.sub H.zeta_smooth)) fun _ => H.vSize_inner

end Face
end Curvature.Optical.FixedFace.Traces
