import Curvature.Introduction.Development.Slabs.Basic
import Curvature.Optical.Lapse.FixedExterior.Slice

/-!
# The fixed exterior cutoff for scalar and vector symbols

Lemma `st:lapse:fixed-exterior:bound`. The components of the operator in the frame
`(T,e_1,e_2,e_3)` are bounded on every slice by the spatial-derivative estimate, with a gain `η`
from the shell sum of `□u` and `κ^m` from the powers of `β`. The squared length is a sum of at most
four squared moduli and the density is at most `(6K³)^{1/2}`. Fubini's theorem and `S ≤ 1` give the
estimate on the slab. The constants depend only on `K` and `B`.
-/

open Filter Set Module Manifold IsManifold MeasureTheory
open scoped ContDiff ENNReal Manifold Topology RealInnerProductSpace

noncomputable section

namespace Curvature.Optical.Lapse.FixedExterior
open AngularGeometry
open AngularGeometry.NormalSlab hiding region volume
open SlabCalculus hiding first
open Angular (Space Sphere)
open PhaseSlab (size space size_nonneg size_eq_zero sliceVolume flatVolume density)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold 𝓘(ℝ,Space) ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {J : Time.Domain}
    {D : NormalSlab J Space M} {χ : OpenPartialHomeomorph M Space} {u : ℝ × M × Sphere → ℝ}
    {K R₀ R₁ B s₀ s₁ t : ℝ} {E : ℤ → ℝ} {q : M → ℂ} {h : Space → ℂ} {m r : ℕ}

private theorem square_constant {a : ℝ} (ha : 0 ≤ a) (T : ℝ≥0∞) :
    ENNReal.ofReal a * (4 * T^2) = (ENNReal.ofReal √(4 * a) * T)^2 := by
  rw [mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity),
    ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  ring

namespace ExteriorPhase
variable (P : ExteriorPhase D χ u R₀)
include P

/-- The length on a slice is controlled by the components in `L²(dx)`. -/
theorem slice_square (hq : ExteriorCutoff χ B R₁ q) (d : AnnulusDatum s₀ s₁ h) (hK : 0 ≤ K)
    (hg : ∀ t ∈ J.carrier, ∀ x ∈ outside R₀, ∀ i k,
      |Buffer.coefMatrix (D.spatialIn χ (t,x)) i k| ≤ K) (ht : t ∈ J.carrier) (m r : ℕ)
    {T : ℝ≥0∞} (hT : ∀ I : Fin r → Fin 4, eLpNorm (fun x =>
      operator D u q m r h (t,χ.symm x) fun k => slabFrame D χ (t,χ.symm x) (I k)) 2
        (volume.restrict (outside R₀)) ≤ T) :
    eLpNorm (fun x => size D (t,x) (operator D u q m r h (t,x))) 2 (sliceVolume D t) ^ 2 ≤
      ENNReal.ofReal √(6 * K^3) * (4^r * T^2) := by
  have hs := fun x h0 => (hq.support x h0).1
  have hr : ∀ x ∈ outside R₀, x ∈ χ.target := fun x hx => by
    rw [P.range]
    exact hx
  let F : M → ℝ := fun x => size D (t,x) (operator D u q m r h (t,x))
  have hF : Measurable F := by
    have h1 := (P.size_borel hs hq.smooth.continuous d m r).comp (measurable_prodMk_left (x := t))
    refine (congrArg Measurable (funext fun x => ?_)).mp h1
    exact indicator_of_mem (show (t,x) ∈ space J M from ⟨ht,mem_univ _⟩)
      fun p => size D p (operator D u q m r h p)
  let Q : (Fin r → Fin 4) → Space → ℂ := fun I x =>
    operator D u q m r h (t,χ.symm x) fun k => slabFrame D χ (t,χ.symm x) (I k)
  have hO : MeasurableSet (outside R₀) := (outside_open R₀).measurableSet
  have hp (x : Space) (hx : x ∈ outside R₀) : ‖F (χ.symm x)‖ₑ ^ 2 = ∑ I, ‖Q I x‖ₑ ^ 2 := by
    have h1 := P.size_components (p := (t,χ.symm x)) ht (χ.map_target (hr x hx))
      (operator D u q m r h (t,χ.symm x))
    rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),Real.norm_eq_abs,sq_abs]
    rw [show F (χ.symm x) ^ 2 = _ from h1,ENNReal.ofReal_sum_of_nonneg fun I _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
  have hQ (I) : AEMeasurable (fun x => ‖Q I x‖ₑ ^ 2) (volume.restrict (outside R₀)) := by
    refine aemeasurable_restrict_of_measurable_subtype hO ?_
    have hm : ∀ x : ↥(outside R₀), (t,χ.symm x.val) ∈ J.carrier ×ˢ χ.source := fun x =>
      ⟨ht,χ.map_target (hr x.val x.property)⟩
    have hc : ContinuousOn χ.symm (outside R₀) := χ.symm.continuousOn.mono hr
    have hi : Measurable fun x : ↥(outside R₀) => χ.symm x.val :=
      (continuousOn_iff_continuous_restrict.mp hc).measurable
    refine (Measurable.enorm ?_).pow_const 2
    refine P.operator_pull hs hq.smooth.continuous d m r (f := fun x : ↥(outside R₀) =>
      (t,χ.symm x.val)) (measurable_const.prodMk hi) hm
      (X := fun x k => slabFrame D χ (t,χ.symm x.val) (I k)) fun k => ?_
    have h1 (i : Fin 4) : Measurable fun x : ↥(outside R₀) => (Fin.cons 0
        (fun i => Initial.Continuity.frame (Buffer.coefMatrix (D.spatialIn χ (t,x.val))) i) :
          Fin 4 → Space) i := by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact measurable_const
      · have h2 : ContinuousOn (fun x : Space =>
            Initial.Continuity.frame (Buffer.coefMatrix (D.spatialIn χ (t,x))) j) (outside R₀) :=
          (P.frame_joint j).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            (P.slice_maps ht)
        exact (continuousOn_iff_continuous_restrict.mp h2).measurable
    refine (congrArg Measurable (funext fun x => ?_)).mp (h1 (I k))
    have h3 := P.slabFrame_coords (p := (t,χ.symm x.val)) (hm x).2 (I k)
    rw [show ClosedData.coords χ (t,χ.symm x.val) = (t,x.val) from
      Prod.ext rfl (χ.right_inv (hr x.val x.property))] at h3
    exact h3.symm
  have hsupp : Function.support (fun x => ‖F x‖ₑ ^ 2) ⊆ χ.source := by
    intro x hx
    by_contra h0
    refine hx ?_
    have h1 : F x = 0 := by
      change size D (t,x) (operator D u q m r h (t,x)) = 0
      rw [operator_zero (p := (t,x)) (not_not.mp fun h => h0 (hs x h))]
      exact (size_eq_zero D _).mpr rfl
    change ‖F x‖ₑ ^ 2 = 0
    rw [h1,enorm_zero,zero_pow two_ne_zero]
  rw [square_lintegral,PhaseSlab.lintegral_sliceVolume D P.chart ht (hF.enorm.pow_const 2) hsupp,
    P.range]
  calc ∫⁻ x in outside R₀, ‖F (χ.symm x)‖ₑ ^ 2 * ENNReal.ofReal (density D χ (t,x))
      ≤ ∫⁻ x in outside R₀, ENNReal.ofReal √(6 * K^3) * ∑ I, ‖Q I x‖ₑ ^ 2 := by
        refine setLIntegral_mono' hO fun x hx => ?_
        rw [hp x hx,mul_comm]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (density_le P.chart hK (P.slice_maps ht hx) (hg t ht x hx))) _
    _ = ENNReal.ofReal √(6 * K^3) * ∑ I, ∫⁻ x in outside R₀, ‖Q I x‖ₑ ^ 2 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_finsetSum' _ fun I _ => hQ I]
    _ ≤ ENNReal.ofReal √(6 * K^3) * ∑ _I : Fin r → Fin 4, T^2 := by
        refine mul_le_mul_right (Finset.sum_le_sum fun I _ => ?_) _
        rw [← square_lintegral (Q I)]
        exact ENNReal.pow_le_pow_left (hT I)
    _ = ENNReal.ofReal √(6 * K^3) * (4^r * T^2) := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
          nsmul_eq_mul]
        norm_num

/-- The estimate on a slab of length at most one follows from the slice estimates. -/
theorem slab_norm (hq : ExteriorCutoff χ B R₁ q) (d : AnnulusDatum s₀ s₁ h) (m r : ℕ)
    (hJ : volume J.carrier ≤ 1) {T : ℝ≥0∞} (hT : ∀ t ∈ J.carrier,
      eLpNorm (fun x => size D (t,x) (operator D u q m r h (t,x))) 2 (sliceVolume D t) ≤ T) :
    eLpNorm (fun p => size D p (operator D u q m r h p)) 2 (flatVolume D) ≤ T := by
  have hs := fun x h0 => (hq.support x h0).1
  let F : ℝ × M → ℝ := fun p => size D p (operator D u q m r h p)
  have hF := P.size_borel hs hq.smooth.continuous d m r
  have he : F =ᵐ[flatVolume D] (space J M).indicator F := by
    have h0 : ∀ᵐ p ∂flatVolume D, p ∈ space J M := by
      rw [ae_iff]
      exact PhaseSlab.flatVolume_compl D
    exact h0.mono fun p hp => (indicator_of_mem hp F).symm
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
  change eLpNorm F 2 (flatVolume D) ^ 2 ≤ _
  rw [eLpNorm_congr_ae he,square_lintegral,
    PhaseSlab.lintegral_flatVolume D (hF.enorm.pow_const 2)]
  calc ∫⁻ t in J.carrier, ∫⁻ x, ‖(space J M).indicator F (t,x)‖ₑ ^ 2 ∂sliceVolume D t
      ≤ ∫⁻ _ in J.carrier, T^2 := by
        refine setLIntegral_mono' (PhaseSlab.carrier_measurable J) fun t ht => ?_
        have h1 : (fun x => ‖(space J M).indicator F (t,x)‖ₑ ^ 2) = fun x => ‖F (t,x)‖ₑ ^ 2 :=
          funext fun x => by
            rw [indicator_of_mem (show (t,x) ∈ space J M from ⟨ht,mem_univ _⟩)]
        rw [h1,← square_lintegral fun x => F (t,x)]
        exact ENNReal.pow_le_pow_left (hT t ht)
    _ ≤ T^2 := by
        rw [setLIntegral_const]
        exact mul_le_of_le_one_right' hJ

end ExteriorPhase

omit [IsManifold 𝓘(ℝ,Space) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] in
/-- The operator does not depend on the representative of the datum. -/
theorem operator_congr {h h' : Space → ℂ} (hh : h =ᵐ[volume] h') (p : ℝ × M) :
    operator D u q m r h p = operator D u q m r h' p := synthesis_congr _ _ hh

/-- **Fixed exterior cutoff for scalar and vector symbols.** The constants depend only on the
bounds. The integrals converge absolutely, give one Borel section over the closed slab, including
both time faces, and gain `η κ^m`, on every slice and on the slab. The rank is `r ≤ 1`. -/
theorem exterior_bound {K R₀ R₁ B : ℝ} (hK : 1 ≤ K) (hR₀ : 1 ≤ R₀) (hR₁ : 2 * R₀ < R₁)
    (hB : 1 ≤ B) : ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ {S : ℝ} (hS : 0 < S), S ≤ 1 → ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]
      [IsManifold 𝓘(ℝ,Space) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
      [BorelSpace M] {D : NormalSlab (Time.Domain.closedInterval hS) Space M}
      {χ : OpenPartialHomeomorph M Space} {u : ℝ × M × Sphere → ℝ} {η : ℝ} {E : ℤ → ℝ}
      {q : M → ℂ}, ExteriorPhase D χ u R₀ → 0 < η → η ≤ min ratio η₀ → Envelope R₀ (K*η) E →
      ExteriorBounds D χ u K R₀ E → ExteriorCutoff χ B R₁ q → ∀ (m : ℕ) {r : ℕ}, r ≤ 1 →
      ∀ {s₀ s₁ : ℝ} {h : Space → ℂ}, AnnulusDatum s₀ s₁ h →
        (∀ p : ℝ × M, p.1 ∈ Icc 0 S →
          Integrable (integrand (fun θ => u (p.1,p.2,θ)) (symbol D u q m r p) h)) ∧
        BorelSection (Time.Domain.closedInterval hS) (operator D u q m r h) ∧
        (∀ t ∈ Icc 0 S,
          eLpNorm (fun x => size D (t,x) (operator D u q m r h (t,x))) 2 (sliceVolume D t) ≤
            ENNReal.ofReal (C * η * ratio^m) * eLpNorm h 2 volume) ∧
        eLpNorm (fun p => size D p (operator D u q m r h p)) 2 (flatVolume D) ≤
          ENNReal.ofReal (C * η * ratio^m) * eLpNorm h 2 volume := by
  obtain ⟨η₀,hη₀,C,hC,hb⟩ := slice_bound hK hB
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  let c : ℝ := √(4 * √(6 * K^3))
  have hc : 0 < c := by positivity
  refine ⟨η₀,hη₀,c*C,by positivity,?_⟩
  intro S hS hS₁ M _ _ _ _ _ _ _ D χ u η E q P hη hη' hE b hq m r hr s₀ s₁ h d
  have hs := fun x h0 => (hq.support x h0).1
  have hslice : ∀ t ∈ Icc 0 S,
      eLpNorm (fun x => size D (t,x) (operator D u q m r h (t,x))) 2 (sliceVolume D t) ≤
        ENNReal.ofReal (c * C * η * ratio^m) * eLpNorm h 2 volume := by
    intro t ht
    let T := ENNReal.ofReal (C * η * ratio^m) * eLpNorm h 2 volume
    have hT : ∀ I : Fin r → Fin 4, eLpNorm (fun x =>
        operator D u q m r h (t,χ.symm x) fun k => slabFrame D χ (t,χ.symm x) (I k)) 2
          (volume.restrict (outside R₀)) ≤ T := by
      intro I
      have h1 := hb hR₀ hR₁ hη (hη'.trans (min_le_right _ _)) hE (P.slice_fields b hK ht hr I)
        (P.slice_cutoff hq) m d.lower d.upper t (d.square.restrict (annulus s₀ s₁))
      simp only [P.operator_slice hs d m r I ht]
      exact h1.trans (mul_le_mul_right (eLpNorm_mono_measure h Measure.restrict_le_self) _)
    have h2 := P.slice_square hq d hK₀.le b.metric_le ht m r hT
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp (h2.trans ?_)
    have h4 : (4:ℝ≥0∞)^r ≤ 4 := by
      calc (4:ℝ≥0∞)^r ≤ 4^1 := pow_le_pow_right₀ (by norm_num) hr
        _ = 4 := pow_one 4
    calc ENNReal.ofReal √(6 * K^3) * (4^r * T^2)
        ≤ ENNReal.ofReal √(6 * K^3) * (4 * T^2) :=
          mul_le_mul_right (mul_le_mul_left h4 _) _
      _ = (ENNReal.ofReal c * T)^2 := square_constant (Real.sqrt_nonneg _) T
      _ = (ENNReal.ofReal (c * C * η * ratio^m) * eLpNorm h 2 volume)^2 := by
          rw [← mul_assoc,← ENNReal.ofReal_mul hc.le]
          congr 3
          ring
  refine ⟨fun p hp => P.converges hs d m r hp,P.operator_borel hs hq.smooth.continuous d m r,
    hslice,P.slab_norm hq d m r ?_ hslice⟩
  change volume (Icc 0 S) ≤ 1
  rw [Real.volume_Icc,sub_zero]
  exact ENNReal.ofReal_le_one.mpr hS₁

end Curvature.Optical.Lapse.FixedExterior
