import Curvature.Optical.Massive.Graph.Pivot
import Curvature.Heat.Parameter.Energy

/-!
# Continuity of the compact part of a distribution-valued family

A jointly continuous family on one compact spatial support gives a
continuous map into every nonpositive Fourier order. A fixed summand
can be left in the target distribution space.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Massive.ContinuousInverse

open Sharp (X)
open Sobolev (L2Class Hs)
open Sobolev.VectorDistribution

variable {I W : Type*} [TopologicalSpace I]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

omit [CompleteSpace W] in
private theorem compact_L2 {f : I → X → W} (hf : Continuous (Function.uncurry f))
    {K : Set X} (hK : IsCompact K) (hz : ∀ t x, x ∉ K → f t x = 0)
    (u : I → L2Class 2 W) (hu : ∀ t, ⇑(u t) =ᵐ[volume] f t) :
    Continuous u := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  let F (s : I) (x : X) := ‖f s x - f t x‖ ^ 2
  have he (s : I) : ‖u s - u t‖^2 = ∫ x, F s x := by
    rw [Sobolev.l2_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (u s) (u t),hu s,hu t] with x hx hs ht
    rw [hx,Pi.sub_apply,hs,ht]
  have ht : Continuous (f t) := hf.comp (.prodMk_right t)
  have hc : Continuous (fun s => ∫ x, F s x) := by
    refine continuousOn_univ.mp (continuousOn_integral_of_compact_support hK
      ((hf.sub (ht.comp continuous_snd)).norm.pow 2).continuousOn ?_)
    intro s x _ hx
    simp [F,hz s x hx,hz t x hx]
  simp_rw [← he] at hc
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by
    simpa only [Real.sqrt_sq (norm_nonneg _),sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
      Real.sqrt_zero] using (hc.tendsto t).sqrt)

variable [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]

theorem compact {a : ℝ} (ha : a ≤ 0) {f : I → X → W}
    (hf : Continuous (Function.uncurry f)) {K : Set X} (hK : IsCompact K)
    (hz : ∀ t x, x ∉ K → f t x = 0) (Z : I → Hs a 2 W) (v : Space 2 ℂ W)
    (he : ∀ t, complexInjection a (Z t) =
      L1Loc.injection (L1Loc.ofFunction ℂ
        (show Continuous (f t) from hf.comp (.prodMk_right t)).locallyIntegrable) + v) :
    Continuous Z := by
  have hm (t : I) : MemLp (f t) 2 volume :=
    (show Continuous (f t) from hf.comp (.prodMk_right t)).memLp_of_hasCompactSupport
      (HasCompactSupport.intro hK (hz t))
  let u (t : I) : L2Class 2 W := (hm t).toLp (f t)
  let z (t : I) := (Hs.zeroEquiv 2 W).symm (u t)
  let y (t : I) := Hs.lower ha (z t)
  have hu (t : I) : ⇑(u t) =ᵐ[volume] f t := (hm t).coeFn_toLp
  have hc : Continuous y := (Hs.lower ha).continuous.comp
    ((Hs.zeroEquiv 2 W).symm.continuous.comp (compact_L2 hf hK hz u hu))
  have hy (t : I) : complexInjection a (Z t) = complexInjection a (y t) + v := by
    have hl : complexInjection a (y t) = complexInjection 0 (z t) := by
      refine Subtype.ext (funext fun φ => ?_)
      simp only [complexInjection_apply,y,Hs.action_lower]
    rw [he,hl,← Graph.physical_as le_rfl]
    congr 2
    apply L1Loc.ext
    have hr := Graph.physical_ae le_rfl (z t)
    rw [Hs.physical_zero,show z t = _ from rfl,LinearIsometryEquiv.apply_symm_apply] at hr
    exact (L1Loc.repr_ofFunction ℂ _).trans ((hu t).symm.trans hr.symm)
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hZ : Z = fun s => y s + (Z t - y t) := by
    ext1 s
    apply complexInjection_injective a
    rw [map_add,map_sub,hy s,hy t]
    abel
  exact hZ ▸ (hc.add continuous_const).continuousAt

end Curvature.Optical.Massive.ContinuousInverse
