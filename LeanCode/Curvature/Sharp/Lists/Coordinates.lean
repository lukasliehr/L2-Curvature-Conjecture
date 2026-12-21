import Curvature.Sharp.Lists.Slots

/-!
# Coordinates of the lifted product

The assembled classes really do have the prescribed component
formula. In particular at the negative order used on a slab,
no choice of a spatial representative of an H⁻² class is needed.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

namespace Lists

variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]
    {T s : ℝ} (β : ι → κ → η → ℂ)

theorem read_combine {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [DecidableEq η]
    (embed : η → V → W) (read : η → W →L[ℂ] V)
    (he : ∀ c d v, read c (embed d v) = if c = d then v else 0)
    (f : ι → κ → V) (c : η) :
    read c (combine β embed f) = ∑ a, ∑ b, β a b c • f a b := by
  simp [combine,map_sum,he]

theorem read_pin [DecidableEq η] (c d : η) (v : ℂ) :
    coord (EuclideanSpace.basisFun η ℂ) c (pin d v) = if c = d then v else 0 := by
  change pin d v c = _
  rw [pin,ContinuousLinearMap.toSpanSingleton_apply,PiLp.smul_apply,EuclideanSpace.basisFun_apply]
  rw [show (EuclideanSpace.single d (1:ℂ)) c = if c = d then 1 else 0 from
    PiLp.single_apply 2 ℂ d 1 c]
  simp

theorem read_pinLp [DecidableEq η] (c d : η) (v : L2Class 2 ℂ) :
    coordinateLp (EuclideanSpace.basisFun η ℂ) c (pinLp d volume 2 v) =
      if c = d then v else 0 := by
  apply Lp.ext
  filter_upwards [coordinateLp_apply (EuclideanSpace.basisFun η ℂ) c (pinLp d volume 2 v),
    pinLp_ae d v,Lp.coeFn_zero ℂ 2 (volume : Measure X)] with x he hp hz
  rw [he,hp]
  change coord (EuclideanSpace.basisFun η ℂ) c (pin d (v x)) = _
  rw [read_pin]
  split
  · rfl
  · exact hz.symm

theorem read_pinH [DecidableEq η] (c d : η) (v : H s ℂ) :
    coordinateH (EuclideanSpace.basisFun η ℂ) c s (pinH d s v) =
      if c = d then v else 0 := by
  apply (Hs.store s 2 ℂ).injective
  change coordinateLp (EuclideanSpace.basisFun η ℂ) c (pinLp d volume 2 v.stored) = _
  rw [read_pinLp]
  split <;> rfl

theorem read_pinD [DecidableEq η] (c d : η) (v : D T ℂ) :
    coordinateD (EuclideanSpace.basisFun η ℂ) c T (pinD d T v) =
      if c = d then v else 0 := by
  apply Lp.ext
  filter_upwards [coordinateD_ae (EuclideanSpace.basisFun η ℂ) c (pinD d T v),pinD_ae d v,
    Lp.coeFn_zero (H (-2) ℂ) 1 (time T)] with t he hp hz
  rw [he,hp,read_pinH]
  split
  · rfl
  · exact hz.symm

theorem read_l2 (f : ι → κ → L2Class 2 ℂ) (c : η) :
    coordinateLp (EuclideanSpace.basisFun η ℂ) c
      (combine β (fun d => pinLp d volume 2) f) = ∑ i, ∑ j, β i j c • f i j := by
  classical
  exact read_combine β (fun d => pinLp d volume 2)
    (coordinateLp (EuclideanSpace.basisFun η ℂ)) read_pinLp f c

theorem read_h (f : ι → κ → H s ℂ) (c : η) :
    coordinateH (EuclideanSpace.basisFun η ℂ) c s
      (combine β (fun d => pinH d s) f) = ∑ i, ∑ j, β i j c • f i j := by
  classical
  exact read_combine β (fun d => pinH d s)
    (fun d => coordinateH (EuclideanSpace.basisFun η ℂ) d s) read_pinH f c

theorem read_d (f : ι → κ → D T ℂ) (c : η) :
    coordinateD (EuclideanSpace.basisFun η ℂ) c T
      (combine β (fun d => pinD d T) f) = ∑ i, ∑ j, β i j c • f i j := by
  classical
  exact read_combine β (fun d => pinD d T)
    (fun d => coordinateD (EuclideanSpace.basisFun η ℂ) d T) read_pinD f c

end Lists
end Curvature.Sharp
