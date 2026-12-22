import Curvature.TransportCap.Time

/-!
# Coarea bounds for the absolute caps

Lemma `st:a17-transport-cap:coarea` for tensor symbols on the slab. The estimates of `Estimates`
are applied to the components in a Borel frame. The numerical constant is 64, and the additional
factor `c_* ≤ 1` is dropped. A restriction to a Borel set is an indicator in the symbol.
-/

open Filter Set MeasureTheory Module
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.TransportCap

open Angular (Sphere σ)
open Optical.AngularGeometry Optical.PhaseSlab
open Tensor (ComplexTensor complexComponents)

section Tensor

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [MeasurableSpace M]
    [MeasurableSpace E] {D : NormalSlab J E M} {r s : ℕ} {p : ℝ × M}

/-- The product of a complex scalar and a complex tensor. -/
def scale (z : ℂ) (T : ComplexTensor E r s) : ComplexTensor E r s :=
  (z.re • T.1 - z.im • T.2,z.re • T.2 + z.im • T.1)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] in
theorem components_scale (b : Basis (Fin 3) ℝ E) (z : ℂ) (T : ComplexTensor E r s) :
    complexComponents b (scale z T) = z • complexComponents b T := by
  funext i
  refine Complex.ext ?_ ?_
  · simp [complexComponents,scale]
  · simp [complexComponents,scale]

theorem SliceFrame.tensor_scale (e : SliceFrame D) (z : ℂ) (T : ComplexTensor E r s) :
    e.tensor p (scale z T) = z • e.tensor p T :=
  congrArg (WithLp.toLp 2) (components_scale (e.basis p) z T)

end Tensor

namespace CapData

variable {S : ℝ} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [MeasurableSpace M] [MeasurableSpace E] (d : CapData S E M) {r s : ℕ} {p : ℝ × M}
    {a : ℤ} {k : ℕ} {q : ℝ≥0∞} {H : ℝ × M → Sphere → ComplexTensor E r s}

/-- The additional factor `c_*` is at most one. -/
private theorem drop {x : ℝ} (hx : 0 ≤ x) (N : ℝ≥0∞) :
    ENNReal.ofReal (64 * d.c * x) * N ≤ ENNReal.ofReal (64 * x) * N := by
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have := mul_le_mul_of_nonneg_right d.le_one hx
  linarith

private theorem power_nonneg : 0 ≤ (d.K * d.c) ^ k :=
  pow_nonneg (mul_nonneg (zero_le_one.trans d.one_le_K) d.pos.le) _

/-- If `γ_ν = 0` the absolute cap vanishes at every point, for any symbol. -/
theorem absolute_zero (ha : a ∈ Icc (-2:ℤ) 1) (hγ : d.γ = 0) (p : ℝ × M) :
    d.absolute a k H p = 0 := by
  let o : Operator (univ : Set Unit) :=
    ⟨d.toDatum,1,le_rfl,fun _ _ => 0,fun _ _ => 0,.univ,by fun_prop,by fun_prop,fun _ _ _ _ => by
      simpa using d.pos.le⟩
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ae_restrict_of_ae (Operator.zero_mass (o := o) ha hγ)] with θ hθ
  rcases hθ with h | h
  · have h' : d.η θ = 0 := h
    rw [h',ENNReal.ofReal_zero,zero_mul,zero_mul,zero_mul]
  · have h' := h (d.u p θ)
    have h2 : d.F a θ (d.u p θ) = 0 := h'
    rw [h2,enorm_zero,mul_zero]

/-- The part of a symbol over a set of points of the slab. -/
def part (Y : Set (ℝ × M)) (H : ℝ × M → Sphere → ComplexTensor E r s) (p : ℝ × M) (θ : Sphere) :
    ComplexTensor E r s := Y.indicator (fun p => H p θ) p

omit [MeasurableSpace M] [MeasurableSpace E] in
theorem tensorLength_zero {J : Time.Domain} (D : NormalSlab J E M) (p : ℝ × M) :
    tensorLength D p (0 : ComplexTensor E r s) = 0 := by
  by_cases hp : p.1 ∈ J.carrier
  · rw [tensorLength_eq hp]
    change Real.sqrt (Tensor.complexMetricPair (lower D hp) (0 : ComplexTensor E r s) 0).re = 0
    have : (Tensor.complexMetricPair (lower D hp) (0 : ComplexTensor E r s) 0).re = 0 := by
      change Tensor.metricPair _ r s 0 0 + Tensor.metricPair _ r s 0 0 = 0
      rw [map_zero,add_zero]
    rw [this,Real.sqrt_zero]
  · exact dif_neg hp

theorem part_length (Y : Set (ℝ × M)) (p : ℝ × M) (θ : Sphere) :
    tensorLength d.slab p (part Y H p θ) =
      Y.indicator (fun p => tensorLength d.slab p (H p θ)) p := by
  by_cases hp : p ∈ Y
  · rw [indicator_of_mem hp,part,indicator_of_mem hp]
  · rw [indicator_of_notMem hp,part,indicator_of_notMem hp,tensorLength_zero]

/-- Multiplication by an indicator on the slab commutes with the absolute cap. -/
theorem absolute_part (Y : Set (ℝ × M)) :
    d.absolute a k (part Y H) = Y.indicator (d.absolute a k H) := by
  funext p
  by_cases hp : p ∈ Y
  · rw [indicator_of_mem hp]
    exact lintegral_congr fun θ => by rw [part_length,indicator_of_mem hp]
  · rw [indicator_of_notMem hp]
    refine (lintegral_congr fun θ => ?_).trans lintegral_zero
    rw [part_length,indicator_of_notMem hp,ENNReal.ofReal_zero,mul_zero,zero_mul]

theorem borel_part {Y : Set (ℝ × M)} (hY : MeasurableSet Y) (hH : d.Borel H) :
    d.Borel (part Y H) := fun χ hχ b I => by
  classical
  have hg : Measurable fun z : ↥((d.J.carrier ×ˢ χ.source) ×ˢ d.cap) => if z.val.1 ∈ Y then
      complexComponents (Atlas.coordinateBasis hχ z.property.1.2 b) (H z.val.1 z.val.2) I else 0 :=
    Measurable.ite (hY.preimage (measurable_fst.comp measurable_subtype_coe)) (hH χ hχ b I)
      measurable_const
  refine Eq.mp (congrArg Measurable (funext fun z => ?_)) hg
  by_cases hz : z.val.1 ∈ Y
  · refine (if_pos hz).trans ?_
    rw [part,indicator_of_mem hz]
  · refine (if_neg hz).trans ?_
    rw [part,indicator_of_notMem hz]
    refine Complex.ext ?_ ?_
    · change 0 = Tensor.components _ r s 0 I
      rw [map_zero]
      rfl
    · change 0 = Tensor.components _ r s 0 I
      rw [map_zero]
      rfl

variable [IsManifold 𝓘(ℝ,E) ∞ M] [BorelSpace M] [SecondCountableTopology M] [BorelSpace E]

/-- The own norm of a tensor symbol. -/
def own (q : ℝ≥0∞) (H : ℝ × M → Sphere → ComplexTensor E r s) : ℝ≥0∞ :=
  TransportCap.own d.face d.cap q fun p θ => tensorLength d.slab p (H p θ)

/-- The essential supremum over the cap of the slab norms of a tensor symbol. -/
def bulk (q : ℝ≥0∞) (H : ℝ × M → Sphere → ComplexTensor E r s) : ℝ≥0∞ :=
  essSup (fun θ => eLpNorm (fun p => tensorLength d.slab p (H p θ)) q d.dV) (σ.restrict d.cap)

theorem ae_slab : ∀ᵐ p ∂d.dV, p.1 ∈ Icc 0 S :=
  (show ∀ᵐ p ∂d.dV, p ∈ space d.J M from mem_ae_iff.mpr d.dV_compl).mono fun _ hp => hp.1

omit [IsManifold 𝓘(ℝ,E) ∞ M] [BorelSpace M] [SecondCountableTopology M] [BorelSpace E] in
theorem array_length (e : SliceFrame d.slab) (hp : p.1 ∈ Icc 0 S) (θ : Sphere) :
    ‖d.array e H p θ‖ₑ = ‖tensorLength d.slab p (H p θ)‖ₑ := by
  have h := tensor_length e hp (H p θ)
  have h0 : 0 ≤ tensorLength d.slab p (H p θ) := h ▸ norm_nonneg _
  rw [Real.enorm_of_nonneg h0,← ofReal_norm]
  exact congrArg ENNReal.ofReal h

theorem own_array (e : SliceFrame d.slab) :
    TransportCap.own d.face d.cap q (d.array e H) = d.own q H :=
  congrArg (fun f => essSup f ((σ.restrict d.cap).prod volume)) (funext fun z =>
    eLpNorm_congr_enorm_ae ((d.face_mem z.2 z.1).mono fun _ hp => d.array_length e hp.1 z.1))

theorem bulk_array (e : SliceFrame d.slab) :
    essSup (fun θ => eLpNorm (fun p => d.array e H p θ) q d.dV) (σ.restrict d.cap) = d.bulk q H :=
  congrArg (fun f => essSup f (σ.restrict d.cap)) (funext fun θ =>
    eLpNorm_congr_enorm_ae (d.ae_slab.mono fun _ hp => d.array_length e hp θ))

theorem absolute_norm (e : SliceFrame d.slab) : eLpNorm (d.absolute a k H) q d.dV =
    eLpNorm ((d.operator e).absolute a k (d.array e H)) q d.dV :=
  eLpNorm_congr_ae (d.ae_slab.mono fun _ hp => (d.absolute_eq e hp).symm)

/-- If `γ_ν = 0` the signed cap vanishes at every point of the slab, for any symbol. -/
theorem signed_zero (e : SliceFrame d.slab) (ha : a ∈ Icc (-2:ℤ) 1) (hγ : d.γ = 0) (p : ℝ × M) :
    d.signed e a k H p = 0 := Operator.signed_zero (o := d.operator e) ha hγ p

/-- A finite bound in one of the norms gives absolute convergence almost everywhere. -/
theorem converges (hH : d.Borel H) (hq : q ≠ 0) (h : eLpNorm (d.absolute a k H) q d.dV ≠ ⊤) :
    ∀ᵐ p ∂d.dV, d.absolute a k H p < ⊤ := by
  obtain ⟨e⟩ := exists_frame d.slab
  rw [d.absolute_norm e] at h
  filter_upwards [(d.faces e).converges (d.array_borel e hH) hq h,d.ae_slab] with p hp hs
  rwa [d.absolute_eq e hs] at hp

/-- The four coarea bounds of Lemma `st:a17-transport-cap:coarea` with the numerical constant 64.
The first is for `2 ≤ q < ∞`, the second for `1 ≤ q ≤ ∞`, the third for the product with a scalar
symbol and the fourth for a symbol supported in the levels of a bounded interval. -/
theorem coarea_bounds (hH : d.Borel H) (ha : a ∈ Icc (-2:ℤ) 1) (k : ℕ) :
    (∀ q : ℝ≥0∞, 2 ≤ q → q ≠ ⊤ → eLpNorm (d.absolute a k H) q d.dV ≤ ENNReal.ofReal
      (64 * ((d.K * d.c) ^ k * d.Λ ^ (1 - 1 / q.toReal) * d.γ)) * d.own q H) ∧
    (∀ q : ℝ≥0∞, 1 ≤ q → eLpNorm (d.absolute a k H) q d.dV ≤ ENNReal.ofReal
      (64 * ((d.K * d.c) ^ k * d.Λ * d.γ)) * d.bulk q H) ∧
    (∀ m : ℝ × M → Sphere → ℂ, Measurable ((space d.J M ×ˢ d.cap).restrict (Function.uncurry m)) →
      eLpNorm (d.absolute a k fun p θ => scale (m p θ) (H p θ)) (3 / 2) d.dV ≤ ENNReal.ofReal
        (64 * ((d.K * d.c) ^ k * √d.Λ * d.γ)) * (d.own 2 H *
          essSup (fun θ => eLpNorm (fun p => m p θ) 6 d.dV) (σ.restrict d.cap))) ∧
    (∀ q : ℝ≥0∞, 1 ≤ q → q ≤ 2 → ∀ α β : ℝ, α ≤ β →
      (∀ p : ℝ × M, p.1 ∈ Icc 0 S → ∀ θ ∈ d.cap, d.u p θ ∉ Icc α β → H p θ = 0) →
      eLpNorm (d.absolute a k H) q d.dV ≤ ENNReal.ofReal (64 * ((d.K * d.c) ^ k * √d.Λ * d.γ *
        (1 + (β - α)) ^ (1 / q.toReal - 1 / 2))) * d.own q H) := by
  obtain ⟨e⟩ := exists_frame d.slab
  have hK := d.power_nonneg (k := k)
  have hγ := d.γ_nonneg
  have hΛ := d.Λ_pos.le
  have hB := d.array_borel e hH
  have ho (q : ℝ≥0∞) : TransportCap.own d.face (d.operator e).cap q (d.array e H) = d.own q H :=
    d.own_array e
  refine ⟨fun q hq hq' => ?_,fun q hq => ?_,fun m hm => ?_,fun q hq hq' α β hαβ hs => ?_⟩
  · refine Eq.trans_le ?_ (((d.faces e).own_bound (k := k) ha hB hq hq').trans ?_)
    · exact d.absolute_norm e
    · rw [ho]
      refine le_trans (le_of_eq ?_) (d.drop (by positivity) _)
      refine congrArg (fun x => ENNReal.ofReal x * d.own q H) ?_
      change 64 * d.c * (d.K * d.c) ^ k * d.Λ ^ (1 - 1 / q.toReal) * d.γ = _
      ring
  · refine Eq.trans_le ?_ (((d.faces e).bulk_bound (k := k) ha hB hq).trans ?_)
    · exact d.absolute_norm e
    · refine le_trans (le_of_eq ?_) (d.drop (x := (d.K * d.c) ^ k * d.Λ * d.γ) (by positivity) _)
      rw [← d.bulk_array e]
      refine congrArg (fun x => ENNReal.ofReal x * _) ?_
      change 64 * d.c * (d.K * d.c) ^ k * d.Λ * d.γ = _
      ring
  · have he : d.array e (fun p θ => scale (m p θ) (H p θ)) = fun p θ => m p θ • d.array e H p θ :=
      funext fun p => funext fun θ => e.tensor_scale _ _
    refine Eq.trans_le ?_ (((d.faces e).mixed_bound (k := k) ha hB hm).trans ?_)
    · rw [d.absolute_norm e,he]
    · rw [ho]
      refine le_trans (le_of_eq ?_) (d.drop (x := (d.K * d.c) ^ k * √d.Λ * d.γ) (by positivity) _)
      refine congrArg (fun x => ENNReal.ofReal x * _) ?_
      change 64 * d.c * (d.K * d.c) ^ k * √d.Λ * d.γ = _
      ring
  · have hs' : ∀ p ∈ space d.J M, ∀ θ ∈ (d.operator e).cap, (d.operator e).u p θ ∉ Icc α β →
        d.array e H p θ = 0 := fun p hp θ hθ hu => by
      have h := hs p hp.1 θ hθ hu
      have h1 : ‖d.array e H p θ‖ = tensorLength d.slab p (H p θ) := tensor_length e hp.1 _
      rw [h,tensorLength_zero] at h1
      exact norm_eq_zero.mp h1
    have hl : 0 ≤ (1 + (β - α)) ^ (1 / q.toReal - 1 / 2) := Real.rpow_nonneg (by linarith) _
    refine Eq.trans_le ?_ (((d.faces e).interval_bound (k := k) ha hB hq hq' hαβ hs').trans ?_)
    · exact d.absolute_norm e
    · rw [ho]
      refine le_trans (le_of_eq ?_) (d.drop (by positivity) _)
      refine congrArg (fun x => ENNReal.ofReal x * d.own q H) ?_
      change 64 * d.c * (d.K * d.c) ^ k * √d.Λ * d.γ * _ = _
      ring

/-- On a Borel restriction of the slab the bounds hold with the indicator inserted in the symbol,
and this does not increase the symbol norms. -/
theorem coarea_part {Y : Set (ℝ × M)} (hY : MeasurableSet Y) :
    eLpNorm (d.absolute a k H) q (d.dV.restrict Y) = eLpNorm (d.absolute a k (part Y H)) q d.dV ∧
      d.own q (part Y H) ≤ d.own q H ∧ d.bulk q (part Y H) ≤ d.bulk q H := by
  have h (p : ℝ × M) (θ : Sphere) :
      ‖tensorLength d.slab p (part Y H p θ)‖ₑ ≤ ‖tensorLength d.slab p (H p θ)‖ₑ := by
    rw [part_length]
    exact enorm_indicator_le_enorm_self _ _
  refine ⟨?_,own_mono h,essSup_mono_ae (.of_forall fun θ => eLpNorm_mono_enorm fun p => h p θ)⟩
  rw [absolute_part,eLpNorm_indicator_eq_eLpNorm_restrict hY]

end CapData

end Curvature.TransportCap
