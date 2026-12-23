import Curvature.Measure.Coarea.ConnectionIdentities.Gradient
import Curvature.Measure.Coarea.NullSetting.Smooth
import Curvature.Measure.Coarea.SlabDivergence.Adjoint
import Curvature.Measure.Coarea.SlabDivergence.Immersion

/-!
# Slice divergence and spatial adjoints

`sc:coarea:adjoints`. For a slice-tangent C¹ field `X` on a temporal slab
`Div X = div_Σ X + X(log n)`. The trace of `DX` is split along `∇t` and the
slice. The normal part is `X(log n)` because the Hessian of `t` is symmetric.
-/

open Filter Set Manifold Module IsManifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
noncomputable section

namespace Curvature.Coarea

/-- The trace over a splitting into a line and an injected space. -/
theorem trace_split {A B : Type*} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B] (D : A →ₗ[ℝ] A) (θ : A →ₗ[ℝ] ℝ)
    (e : A) (i : B →ₗ[ℝ] A) (π : A →ₗ[ℝ] B) (h : ∀ v, θ v • e + i (π v) = v) :
    LinearMap.trace ℝ A D = θ (D e) + LinearMap.trace ℝ B (π ∘ₗ (D ∘ₗ i)) := by
  have hD : θ.smulRight (D e) + (D ∘ₗ i) ∘ₗ π = D := by
    ext v
    have hv := congrArg D (h v)
    rwa [map_add,map_smul] at hv
  calc LinearMap.trace ℝ A D = LinearMap.trace ℝ A (θ.smulRight (D e) + (D ∘ₗ i) ∘ₗ π) :=
        congrArg _ hD.symm
    _ = _ := by rw [map_add,LinearMap.trace_smulRight,LinearMap.trace_comp_comm']

namespace TemporalSlab

variable {E H M V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [IsManifold I ∞ M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {g : BilinearField I M} {t : M → ℝ} {J : Time.Domain} {P : J → Type*}
    [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] {j : ∀ r, P r → M}
    (h : TemporalSlab (V := V) I g J t P j) {Y : ∀ p : M, TangentSpace I p}

omit [FiniteDimensional ℝ V] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] in
include h in
/-- The tangent space of a slice is the kernel of `dt`. -/
theorem slice_tangent (r : J) (q : P r)
    {v : TangentSpace I (j r q)} (hv : mvfderiv I t (j r q) v = 0) :
    ∃ w, mfderiv 𝓘(ℝ,V) I (j r) q w = v := by
  letI := tangent_finite I (j r q)
  let L := (mfderiv 𝓘(ℝ,V) I (j r) q).toLinearMap
  let τ := (mvfderiv I t (j r q)).toLinearMap
  have hle : LinearMap.range L ≤ LinearMap.ker τ := by
    rintro _ ⟨w,rfl⟩
    exact h.dt_slice r q w
  have hd : finrank ℝ (LinearMap.range L) = finrank ℝ (LinearMap.ker τ) := by
    have h₁ : finrank ℝ (LinearMap.range L) = 3 :=
      (LinearMap.finrank_range_of_inj (h.immersion r q)).trans h.spatial
    have h₂ := LinearMap.finrank_range_add_finrank_ker τ
    rw [LinearMap.range_eq_top.mpr (h.dt_surjective (j r q)),finrank_top,finrank_self,
      show finrank ℝ (TangentSpace I (j r q)) = 4 from h.dimension] at h₂
    omega
  have := Submodule.eq_of_le_of_finrank_eq hle hd
  exact (this ▸ show v ∈ LinearMap.ker τ from hv : v ∈ LinearMap.range L)

omit [IsManifold I ∞ M] [FiniteDimensional ℝ V] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] in
/-- The point of the slice through p. -/
theorem slice_point (p : M) : ∃ q : P ⟨t p,h.values p⟩, j ⟨t p,h.values p⟩ q = p := by
  have : p ∈ range (j ⟨t p,h.values p⟩) := by
    rw [h.levels]
    rfl
  exact this

/-- `div_Σ Y(p)`, the divergence of the restriction of Y to `Σ_{t(p)}` for `g_{t(p)}`. -/
def sliceDivergence (Y : ∀ p : M, TangentSpace I p) (p : M) : ℝ :=
  divergence (h.slice_metric ⟨t p,h.values p⟩).toSmoothMetric
    (restriction (F := V) (j ⟨t p,h.values p⟩) g Y) (h.slice_point p).choose

theorem sliceDivergence_apply (Y : ∀ p : M, TangentSpace I p) (r : J) (q : P r) :
    h.sliceDivergence Y (j r q) =
      divergence (h.slice_metric r).toSmoothMetric (restriction (F := V) (j r) g Y) q := by
  have main (r' : J) (hr : r' = r) (q' : P r') (hq : j r' q' = j r q) :
      divergence (h.slice_metric r').toSmoothMetric (restriction (F := V) (j r') g Y) q' =
        divergence (h.slice_metric r).toSmoothMetric (restriction (F := V) (j r) g Y) q := by
    subst hr
    rw [(h.embedding r').injective hq]
  exact main _ (Subtype.ext (h.level r q)) _ (h.slice_point (j r q)).choose_spec

variable (ht : SmoothScalar I t)
include ht

omit [FiniteDimensional ℝ V] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] in
include h in
theorem lapse_smooth : SmoothScalar I (lapse I g t) := by
  have hG := smooth_gradient h.metric.toSmoothMetric ht
  exact smooth_inv_sqrt (smooth_neg_scalar (smooth_metric_scalar h.metric.toSmoothMetric hG hG))
    fun p => neg_pos.mpr (h.timelike p)

omit [FiniteDimensional ℝ V] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] in
/-- `d(log n)(v) = -g(D_v∇t,∇t)/g(∇t,∇t)`. -/
theorem lapse_log (p : M) (v : TangentSpace I p) :
    mvfderiv I (fun q => Real.log (lapse I g t q)) p v =
      -(g p (h.metric.toSmoothMetric.vectorDerivative (gradient I g t) p v) (gradient I g t p) /
        clockSquare I g t p) := by
  haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hG := (smooth_gradient h.metric.toSmoothMetric ht).c1
  have hj := pair_jet h.metric.toSmoothMetric hG hG
  have hc := (hj.1.differentiable p).hasMFDerivAt
  have hp := h.timelike p
  have hl : HasDerivAt (fun s : ℝ => -(1/2)*Real.log (-s)) (-(1/2)*(-1/(-clockSquare I g t p)))
      (clockSquare I g t p) :=
    ((hasDerivAt_neg _).log (neg_pos.mpr hp).ne').const_mul _
  have he : (fun q => Real.log (lapse I g t q)) =
      fun q => -(1/2)*Real.log (-clockSquare I g t q) := by
    funext q
    rw [lapse,Real.log_inv,Real.log_sqrt (neg_pos.mpr (h.timelike q)).le]
    ring
  have hm := hl.hasFDerivAt.hasMFDerivAt.comp p hc
  have h₁ := DFunLike.congr_fun hm.mfderiv v
  have h₂ := hj.2 p v
  rw [he]
  refine h₁.trans ?_
  change mvfderiv I (fun q => g q (gradient I g t q) (gradient I g t q)) p v *
    (-(1/2)*(-1/(-clockSquare I g t p))) = _
  rw [h₂,h.metric.symm p (gradient I g t p)]
  have := hp.ne
  field_simp
  ring

/-- `Div Y = div_Σ Y + Y(log n)` for a slice-tangent C¹ field. -/
theorem divergence_slice (hY : IsC1Field I Y) (hT : ∀ p, mvfderiv I t p (Y p) = 0) (p : M) :
    divergence h.metric.toSmoothMetric Y p =
      h.sliceDivergence Y p + mvfderiv I (fun q => Real.log (lapse I g t q)) p (Y p) := by
  haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨q,hq⟩ := h.slice_point p
  generalize (⟨t p,h.values p⟩ : J) = r at q hq
  subst hq
  let hg := h.metric.toSmoothMetric
  let hN := (h.slice_metric r).toSmoothMetric
  let G := gradient I g t
  let ι := mfderiv 𝓘(ℝ,V) I (j r) q
  let c := clockSquare I g t (j r q)
  have hc : c < 0 := h.timelike _
  letI := tangent_finite I (j r q)
  letI := tangent_finite 𝓘(ℝ,V) q
  let D := hg.vectorDerivative Y (j r q)
  let Z := restriction (F := V) (j r) g Y
  have hG : IsC1Field I G := (smooth_gradient hg ht).c1
  have hr (x : P r) : mfderiv 𝓘(ℝ,V) I (j r) x (Z x) = Y (j r x) :=
    push_restriction hN (h.slice_tangent r x (hT _))
  have hZ : IsC1Field 𝓘(ℝ,V) Z := restriction_regular hg hN (h.smooth r) hY
  -- the splitting
  let τ := mvfderiv I t (j r q)
  have hτ (v : TangentSpace I (j r q)) : g (j r q) (G (j r q)) v = τ v := hg.gradient_pairing t _ v
  obtain ⟨κ,hκ⟩ := ι.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (h.immersion r q))
  have hκ' (w : TangentSpace 𝓘(ℝ,V) q) : κ (ι w) = w := DFunLike.congr_fun hκ w
  let θ : TangentSpace I (j r q) →ₗ[ℝ] ℝ := c⁻¹ • τ.toLinearMap
  have hθ (v) : θ v = c⁻¹ * τ v := rfl
  let π : TangentSpace I (j r q) →ₗ[ℝ] TangentSpace 𝓘(ℝ,V) q :=
    κ ∘ₗ (LinearMap.id - θ.smulRight (G (j r q)))
  have hsplit (v : TangentSpace I (j r q)) : ∃ w, ι w = v - θ v • G (j r q) := by
    refine h.slice_tangent r q ?_
    change τ _ = 0
    rw [map_sub,map_smul,hθ,smul_eq_mul,← hτ (G (j r q))]
    change τ v - c⁻¹ * τ v * c = 0
    rw [mul_right_comm,inv_mul_cancel₀ hc.ne,one_mul,sub_self]
  have hπ (v : TangentSpace I (j r q)) : ι (π v) = v - θ v • G (j r q) := by
    obtain ⟨w,hw⟩ := hsplit v
    change ι (κ (v - θ v • G (j r q))) = _
    rw [← hw,hκ']
  have ht₀ := trace_split D.toLinearMap θ (G (j r q)) ι.toLinearMap π fun v => by
    change θ v • G (j r q) + ι (π v) = v
    rw [hπ,add_sub_cancel]
  -- the tangential part
  have hs : π ∘ₗ (D.toLinearMap ∘ₗ ι.toLinearMap) = (hN.vectorDerivative Z q).toLinearMap := by
    refine LinearMap.ext fun u => ?_
    apply hN.nondegenerate q
    ext w
    have h₁ := tangent_connection hg hN (h.smooth r) hY hZ hr q u w
    refine Eq.trans ?_ h₁
    change g (j r q) (ι (π (D (ι u)))) (ι w) = g (j r q) (D (ι u)) (ι w)
    rw [hπ,map_sub,sub_apply,map_smul,smul_apply,hτ,show τ (ι w) = 0 from h.dt_slice r q w,
      smul_zero,sub_zero]
  -- the normal part
  have h₂ : θ (D (G (j r q))) =
      mvfderiv I (fun q => Real.log (lapse I g t q)) (j r q) (Y (j r q)) := by
    have hj := (pair_jet hg hG hY).2 (j r q) (G (j r q))
    have h₀ : (fun x => g x (G x) (Y x)) = fun _ => (0:ℝ) := by
      funext x
      rw [show g x (G x) (Y x) = mvfderiv I t x (Y x) from hg.gradient_pairing t x _,hT]
    rw [h₀,mvfderiv_const] at hj
    have hsym := symmetric_gradient hg ht (j r q) (G (j r q)) (Y (j r q))
    rw [h.lapse_log ht,hθ,← hτ]
    have h₃ : g (j r q) (G (j r q)) (D (G (j r q))) =
        -g (j r q) (hg.vectorDerivative G (j r q) (Y (j r q))) (G (j r q)) := by
      rw [← hsym]
      exact eq_neg_of_add_eq_zero_right hj.symm
    rw [h₃]
    change c⁻¹ * _ = -(_ / c)
    ring
  rw [h.sliceDivergence_apply]
  refine ht₀.trans ?_
  rw [hs,add_comm]
  exact congrArg₂ (· + ·) rfl h₂

end TemporalSlab

namespace TemporalSlab

open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} {J : Time.Domain} {P : J → Type*}
    [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace X (P r)] {j : ∀ r, P r → M}
    (h : TemporalSlab (V := X) I g J t P j) [∀ r, IsManifold 𝓘(ℝ,X) ∞ (P r)]
    (hatlas : HasChartExtensions I I (id : M → M)) [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
    [∀ r, SecondCountableTopology (P r)] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis κ ℝ X) {Y : ∀ p : M, TangentSpace I p}

/-- C¹ pairs with compact support intersection. -/
def compactTests (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    Set ((M → ℂ) × (M → ℂ)) :=
  {q | IsC1Map I q.1 ∧ IsC1Map I q.2 ∧ IsCompact (tsupport q.1 ∩ tsupport q.2)}

include h in
omit [IsManifold I ∞ M] [∀ r, IsManifold 𝓘(ℝ,X) ∞ (P r)] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
  [∀ r, SecondCountableTopology (P r)] in
/-- A compact set lies over a closed interval of positive length in J. -/
theorem time_window {K : Set M} (hK : IsCompact K) :
    ∃ t₁ t₂ : J, t₁.val < t₂.val ∧ K ⊆ t ⁻¹' Icc t₁.val t₂.val := by
  obtain ⟨u,hu,v,hv,huv⟩ := J.nontrivial.exists_lt
  have hc : IsCompact (t '' K ∪ {u,v}) :=
    (hK.image h.clock.continuous).union (Set.toFinite {u,v}).isCompact
  have hne : (t '' K ∪ {u,v}).Nonempty := ⟨u,.inr (.inl rfl)⟩
  have hsub : t '' K ∪ {u,v} ⊆ J.carrier := by
    rintro _ (⟨p,-,rfl⟩ | rfl | rfl)
    · exact h.values p
    · exact hu
    · exact hv
  obtain ⟨m,hm⟩ := hc.exists_isLeast hne
  obtain ⟨m',hm'⟩ := hc.exists_isGreatest hne
  refine ⟨⟨m,hsub hm.1⟩,⟨m',hsub hm'.1⟩,?_,fun p hp => ?_⟩
  · exact (hm.2 (.inr (.inl rfl))).trans_lt (huv.trans_le (hm'.2 (.inr (.inr rfl))))
  · exact ⟨hm.2 (.inl ⟨p,hp,rfl⟩),hm'.2 (.inl ⟨p,hp,rfl⟩)⟩

section Tests

variable {f w : M → ℂ} {ν : Measure M} {A : Set M}

omit [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] [BorelSpace M] in
/-- A formula on a set containing the common support gives the formula on the whole space. -/
theorem extend_adjoint {D D' : M → ℂ} (hs : tsupport f ∩ tsupport w ⊆ A)
    (hD : ∀ p, p ∉ tsupport w → D p = 0)
    (hD' : ∀ p, p ∉ tsupport f → D' p = 0)
    (h₁ : IntegrableOn (fun p => f p * D p) A ν) (h₂ : IntegrableOn (fun p => w p * D' p) A ν)
    (h₃ : ∫ p in A, f p * D p ∂ν = -∫ p in A, w p * D' p ∂ν) :
    Integrable (fun p => f p * D p) ν ∧ Integrable (fun p => w p * D' p) ν ∧
      ∫ p, f p * D p ∂ν = -∫ p, w p * D' p ∂ν := by
  have e₁ : ∀ p ∉ A, f p * D p = 0 := by
    intro p hp
    by_cases hf : p ∈ tsupport f
    · have hw : p ∉ tsupport w := fun hw => hp (hs ⟨hf,hw⟩)
      rw [hD p hw,mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hf,zero_mul]
  have e₂ : ∀ p ∉ A, w p * D' p = 0 := by
    intro p hp
    by_cases hf : p ∈ tsupport f
    · rw [image_eq_zero_of_notMem_tsupport fun hw => hp (hs ⟨hf,hw⟩),zero_mul]
    · rw [hD' p hf,mul_zero]
  refine ⟨(integrableOn_iff_integrable_of_support_subset fun p hp =>
      by_contra fun h => hp (e₁ p h)).mp h₁,
    (integrableOn_iff_integrable_of_support_subset fun p hp =>
      by_contra fun h => hp (e₂ p h)).mp h₂,?_⟩
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero e₁,
    setIntegral_eq_integral_of_forall_compl_eq_zero e₂] at h₃

end Tests

variable (ht : SmoothScalar I t) (hY : IsC1Field I Y) (hT : ∀ p, mvfderiv I t p (Y p) = 0)

include hatlas ht hY hT

/-- `sc:coarea:adjoints` for `dV`: `Y^* = -Y - div_Σ Y - Y(log n)`. -/
theorem spatial_volume [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : OrthonormalBasis ι ℝ E) : HasComplexAdjoint I (h.dV a) Y
      (fun p => h.sliceDivergence Y p + mvfderiv I (fun q => Real.log (lapse I g t q)) p (Y p))
      (compactTests I M) := by
  have he : (fun p => h.sliceDivergence Y p +
      mvfderiv I (fun q => Real.log (lapse I g t q)) p (Y p)) =
        divergence h.metric.toSmoothMetric Y :=
    funext fun p => (h.divergence_slice ht hY hT p).symm
  rw [he]
  refine ⟨hY,(continuous_divergence h.metric.toSmoothMetric hatlas hY).measurable,
    fun f w hq => ?_⟩
  obtain ⟨t₁,t₂,hs,hK⟩ := h.time_window hq.2.2
  have hc := hq.2.2.inter_right
    ((isClosed_Icc (a := t₁.val) (b := t₂.val)).preimage h.clock.continuous)
  obtain ⟨h₁,h₂,-,h₃⟩ := h.volume_parts hatlas hs a (EuclideanSpace.basisFun (Fin 3) ℝ) hY hq.1
    hq.2.1 hc
  simp only [hT,mul_zero,Complex.ofReal_zero,integral_zero,sub_zero,add_zero] at h₃
  exact extend_adjoint hK (fun p hp => along_zero hp _) (fun p hp => by
    rw [along_zero hp,image_eq_zero_of_notMem_tsupport hp,mul_zero,add_zero]) h₁ h₂ h₃

/-- `sc:coarea:adjoints` for `dt dμ`: `Y^* = -Y - div_Σ Y`. -/
theorem spatial_joint : HasComplexAdjoint I (h.joint b) Y (h.sliceDivergence Y)
    (compactTests I M) := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  have hn := (h.lapse_smooth ht).map
  have hl : IsC1Map I fun q => Real.log (lapse I g t q) := hn.log fun p => (h.lapse_pos p).ne'
  have he : h.sliceDivergence Y = fun p => divergence h.metric.toSmoothMetric Y p -
      mvfderiv I (fun q => Real.log (lapse I g t q)) p (Y p) :=
    funext fun p => eq_sub_of_add_eq (h.divergence_slice ht hY hT p).symm
  rw [he]
  refine ⟨hY,(continuous_divergence h.metric.toSmoothMetric hatlas hY).measurable.sub
    (hl.continuous_along hY).measurable,fun f w hq => ?_⟩
  obtain ⟨t₁,t₂,hs,hK⟩ := h.time_window hq.2.2
  have hc := hq.2.2.inter_right
    ((isClosed_Icc (a := t₁.val) (b := t₂.val)).preimage h.clock.continuous)
  obtain ⟨h₁,h₂,-,h₃⟩ := h.joint_parts hatlas hs b hY hq.1 hq.2.1 hn hc
  simp only [hT,mul_zero,Complex.ofReal_zero,integral_zero,sub_zero,add_zero] at h₃
  exact extend_adjoint hK (fun p hp => along_zero hp _) (fun p hp => by
    rw [along_zero hp,image_eq_zero_of_notMem_tsupport hp,mul_zero,add_zero]) h₁ h₂ h₃

end TemporalSlab

end Curvature.Coarea
