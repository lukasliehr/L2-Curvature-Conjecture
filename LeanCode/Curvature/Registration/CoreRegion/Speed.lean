import Curvature.Registration.CoreRegion.Tube
import Curvature.Geometry.NormalProduct.Orbit
import Curvature.Geometry.Temporal.ProperTime

/-!
# Comparing a clock with the proper time of a normal segment

For `st:fd217-1:registration` and `st:P0-match:causal:local`, the target
clock advances at least as fast as source proper time. Only the upper
bound on the target lapse is used in this comparison. The velocity is
computed within the original time domain also at an attained face.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.WaveHit
open Harmonic (X)
open Temporal (Leaf)

local notation "S" => 𝓘(ℝ,X)
variable {E E' H H' M M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    [IsManifold I ∞ M] [IsManifold I' ∞ M']
    [T2Space M] [SecondCountableTopology M] [T2Space M'] [SecondCountableTopology M']
    {D : MaximalData} {J J' : Time.Forward} {g : BilinearField I M} {g' : BilinearField I' M'}
    {t : M → ℝ} {t' : M' → ℝ} {ι : D.M → M} {ι' : D.M → M'}
    {F : ℝ × D.M → M} {F' : ℝ × D.M → M'}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    [∀ s : J', ChartedSpace X (Leaf J'.toDomain t' s)]
    [∀ s : J', IsManifold S ∞ (Leaf J'.toDomain t' s)]
    (d : Development D I J g t ι F) (d' : Development D I' J' g' t' ι' F')
    {e : OpenPartialHomeomorph M M'} {a b s : ℝ} {K : Set D.M}

include d in
theorem unit_speed {p : M} {w : TangentSpace I p} (hw : g p w w = -1)
    (ht : 0 < mvfderiv I t p w) (hl : lapse I g t p ≤ 1) :
    1 ≤ mvfderiv I t p w := by
  let c := mvfderiv I t p w
  let n := lapse I g t p
  let T := normal I g t p
  let z := w - c • normalVelocity I g t p
  have hz : mvfderiv I t p z = 0 := by
    rw [show z = w - c • normalVelocity I g t p from rfl,map_sub,map_smul,smul_eq_mul,
      d.space.slab.metric.normalVelocity_clock (d.space.slab.timelike p),mul_one]
    exact sub_self _
  have hn : 0 < n := d.space.slab.lapse_pos p
  have hc : 0 < c := ht
  have ho : g p T z = 0 := d.space.slab.metric.normal_orthogonal hz
  have ho' : g p z T = 0 := (d.space.slab.metric.symm p z T).trans ho
  have hT : g p T T = -1 := d.space.slab.unit _
  have he : w = z + (c * n) • T := by rw [mul_smul]; exact (sub_add_cancel _ _).symm
  have hq : 1 ≤ (c*n)^2 := by
    conv at hw => lhs; rw [he]
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,ho,ho',hT] at hw
    nlinarith only [hw,d.space.slab.kernel_nonneg hz]
  have hi := le_of_sq_le_sq (by simpa using hq : (1:ℝ)^2 ≤ (c*n)^2) (mul_pos hc hn).le
  exact hi.trans (mul_le_of_le_one_right hc.le hl)

include d d' in
theorem speed_bound (he : Match I I' g g' t t' ι ι' a e)
    (hu : ∀ p, t' p ∈ Icc 0 a → lapse I' g' t' p ≤ 1)
    {x : D.M} {v : ℝ} (hv : v ∈ J.carrier) (hs : F (v,x) ∈ e.source) :
    ∃ q, HasDerivWithinAt (fun z => t' (e (F (z,x)))) q J.carrier v ∧
      d.product.rate x v ≤ q := by
  let p := F (v,x)
  let Y := normal I g t p
  let L := mfderiv I I' e p
  have hY : g p Y Y = -1 := d.space.slab.unit p
  have hY' : g' (e p) (L Y) (L Y) = -1 := (he.isometry.metric p hs Y Y).symm.trans hY
  have hpos := ((he.future p hs Y).mp ((d.space.slab.future_iff_dt_pos p Y).mp
    (d.space.slab.normal_future p))).2
  have ht := unit_speed d' hY' hpos (hu _ ⟨J'.nonneg (d'.space.slab.values _),
    (he.target _ (e.map_source hs)).le⟩)
  let u := t' ∘ e
  have hd := he.isometry.differentiable hs
  have hc := d'.space.slab.clock.mdifferentiable one_ne_zero (e p)
  have ho := d.product.orbit x
  have hf := (ho.path.mdifferentiableOn one_ne_zero v hv).hasMFDerivWithinAt
  have hu' : MDifferentiableAt I 𝓘(ℝ,ℝ) u p := hc.comp p hd
  have hcomp := hu'.hasMFDerivAt.comp_hasMFDerivWithinAt v hf
  have h₁ : HasFDerivWithinAt (fun z => u (F (z,x)))
      ((mvfderiv I u p).comp
        (mfderivWithin 𝓘(ℝ,ℝ) I (fun z => F (z,x)) J.carrier v) : ℝ →L[ℝ] ℝ)
      J.carrier v :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp hcomp
  refine ⟨mvfderiv I u (F (v,x)) (normalVelocity I g t (F (v,x))),?_,?_⟩
  · rw [← ho.velocity v hv]
    exact h₁.hasDerivWithinAt
  rw [normalVelocity,map_smul,smul_eq_mul]
  have hh : mvfderiv I u p Y = mvfderiv I' t' (e p) (L Y) :=
    mfderiv_comp_apply p hc hd Y
  change lapse I g t p ≤ lapse I g t p * mvfderiv I u p Y
  rw [hh]
  exact le_mul_of_one_le_right (d.space.slab.lapse_pos p).le ht

include d d' in
theorem clock_segment (he : Match I I' g g' t t' ι ι' a e)
    (hu : ∀ p, t' p ∈ Icc 0 a → lapse I' g' t' p ≤ 1) {x : D.M}
    (hb : 0 ≤ b) (hJ : Icc 0 b ⊆ J.carrier) (hs : ∀ v ∈ Icc 0 b, F (v,x) ∈ e.source) :
    ContinuousOn (fun v => t' (e (F (v,x)))) (Icc 0 b) ∧
      StrictMonoOn (fun v => t' (e (F (v,x)))) (Icc 0 b) ∧
      (∫ v in Icc (0:ℝ) b, d.product.rate x v) ≤ t' (e (F (b,x))) := by
  let f := fun v => t' (e (F (v,x)))
  have ht (v) (hv : v ∈ Icc 0 b) := speed_bound d d' he hu (hJ hv) (hs v hv)
  have hc : ContinuousOn f (Icc 0 b) := fun v hv =>
    ((ht v hv).choose_spec.1.mono hJ).continuousWithinAt
  have hd (v) (hv : v ∈ Ioo 0 b) :
      HasDerivAt f (deriv f v) v ∧ d.product.rate x v ≤ deriv f v := by
    obtain ⟨q,hq,hl⟩ := ht v (Ioo_subset_Icc_self hv)
    have hq' : HasDerivAt f q v := (hq.mono hJ).hasDerivAt (Icc_mem_nhds hv.1 hv.2)
    rwa [hq'.deriv, and_iff_right hq']
  have hr := d.product.rate_positive d.space x
  refine ⟨hc,strictMonoOn_of_deriv_pos (convex_Icc _ _) hc ?_,?_⟩
  · intro v hv
    have hh := hr.positive v (hJ (interior_subset hv))
    rw [interior_Icc] at hv
    exact hh.trans_le (hd v hv).2
  have h₀ : f 0 = 0 := by
    have hx := hs 0 (left_mem_Icc.mpr hb)
    rw [d.initial] at hx
    dsimp only [f]
    rw [d.initial,he.labels x hx,d'.initial_clock]
  have hl := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hb hc
    (fun v hv => (hd v hv).1.hasDerivWithinAt) (hr.continuous.mono hJ).integrableOn_Icc
    (fun v hv => (hd v hv).2)
  rw [h₀,sub_zero,intervalIntegral.integral_of_le hb,← integral_Icc_eq_integral_Ioc] at hl
  exact hl

end Curvature.Registration.WaveHit
