import Curvature.Sharp.Euclidean.Energy.Basic
import Curvature.Sharp.Euclidean.Multiplier
import Curvature.Sharp.Setting.Slices.Value

/-!
# Continuous real representatives and their spatial gradients

The complex trajectory stays in the real image at every time,
including both endpoints. Its oriented integral formula therefore
holds in real spatial L².
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal
noncomputable section

namespace Curvature.Sharp.RealEnergy

open Sobolev (L2Class Hs Complexified Gradient axis embedL2 HasWeakGradient)
open Sobolev.Complexified (embed realPart)
open Fourier.ProductL2 (slice slice_of_ae coe_slice slice_zero slice_mem)

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (u : RealEnergy T E)

theorem slice_embed (w : ℝ × X → E) (t : ℝ) :
    slice volume (embed ∘ w) t = embedL2 (slice volume w t) := by
  by_cases hw : MemLp (fun x => w (t,x)) 2 volume
  · apply slice_of_ae
    filter_upwards [Sobolev.embedL2_ae (slice volume w t),coe_slice hw] with x hx h'
    rw [hx,h']
    rfl
  · have hh : ¬ MemLp (fun x => (embed ∘ w) (t,x)) 2 volume :=
      mt Complexified.memLp_embed_iff.mp hw
    rw [slice_zero hh,slice_zero hw,map_zero]

def value (t : ℝ) : L2Class 2 E := (realPart E).compLpL 2 volume (u.complex.value t)

theorem value_ae : u.value =ᵐ[time T] slice volume u.v := by
  filter_upwards [u.complex.value_ae] with t ht
  change u.complex.value t = slice volume (embed ∘ u.v) t at ht
  rw [slice_embed] at ht
  rw [value,ht]
  apply Lp.ext
  filter_upwards [(realPart E).coeFn_compLpL (embedL2 (slice volume u.v t)),
    Sobolev.embedL2_ae (slice volume u.v t)] with x he hh
  rw [he,hh,Complexified.realPart_embed]

theorem value_joint : ∀ᵐ t ∂time T, ⇑(u.value t) =ᵐ[volume] fun x => u.v (t,x) := by
  filter_upwards [u.value_ae,slice_mem u.v_measurable u.v_mem] with t ht hs
  rw [ht]
  exact coe_slice hs

theorem value_continuous : ContinuousOn u.value (Icc 0 T) :=
  ((realPart E).compLpL 2 volume).continuous.comp_continuousOn u.complex.value_continuous

theorem value_unique {V : ℝ → L2Class 2 E} (hc : ContinuousOn V (Icc 0 T))
    (he : V =ᵐ[time T] slice volume u.v) : EqOn u.value V (Icc 0 T) :=
  Measure.eqOn_Icc_of_ae_eq volume u.pos.ne (u.value_ae.trans he.symm) u.value_continuous hc

theorem embed_value {t : ℝ} (ht : t ∈ Icc 0 T) : embedL2 (u.value t) = u.complex.value t := by
  refine (u.complex.value_unique (embedL2.continuous.comp_continuousOn u.value_continuous)
    ?_ ht).symm
  filter_upwards [u.value_ae] with r hr
  rw [Function.comp_apply,hr]
  exact (slice_embed u.v r).symm

theorem value_increment (s : ℝ) (hs : s ∈ Icc 0 T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    u.value t - u.value s = ∫ r in s..t, slice volume u.dt r := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let L : L2Class 2 E →ₗᵢ[ℝ] L2Class 2 (Complexified E) :=
    ⟨embedL2.toLinearMap,Sobolev.norm_embedL2⟩
  apply Sobolev.embedL2_injective
  rw [map_sub,u.embed_value hs,u.embed_value ht,u.complex.value_increment s hs t ht]
  change (∫ r in s..t, slice volume (embed ∘ u.dt) r) = L (∫ r in s..t, slice volume u.dt r)
  simp_rw [slice_embed]
  exact L.intervalIntegral_comp_comm _

theorem gradient :
    ∀ᵐ t ∂time T, HasWeakGradient ⊤ (u.value t) (fun x => u.dx (t,x)) := by
  filter_upwards [u.complex.gradient,show ∀ᵐ t ∂time T, t ∈ Icc 0 T from
    ae_restrict_mem measurableSet_Icc] with t hg ht
  rw [← u.embed_value ht] at hg
  refine ⟨((Lp.memLp _).locallyIntegrable (by norm_num)).locallyIntegrableOn _,fun i =>
    Sobolev.weakDeriv_embed_iff.mp ?_⟩
  exact (hg.2 i).congr (ae_restrict_of_ae (Sobolev.embedL2_ae _)) EventuallyEq.rfl

theorem sliceGradient : Euclidean.SliceGradient T u.v u.dx := by
  refine ⟨u.dx_mem,?_⟩
  filter_upwards [u.gradient,u.value_joint] with t hg he
  exact ⟨hg.1.congr (ae_restrict_of_ae he),fun i =>
    (hg.2 i).congr (ae_restrict_of_ae he) EventuallyEq.rfl⟩

end Curvature.Sharp.RealEnergy
