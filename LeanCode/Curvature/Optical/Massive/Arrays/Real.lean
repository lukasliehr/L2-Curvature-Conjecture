import Curvature.Optical.CutTrace.Real
import Curvature.Optical.CutTrace.Positive.Entries

/-!
# Real list bounds in the physical Fourier realization

A finite sum of vectors is estimated before choosing spatial
representatives. The scalar projection and insertion arguments also
cover empty component sets and zero-dimensional target spaces.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Distributions Real
noncomputable section

namespace Curvature.Optical.Massive.Arrays

open Sharp (X Cutoff)
open Sharp.ProductEnvelope (RealH)
open Sobolev (Hs L2Class)
open Sobolev.VectorDistribution (complexInjection realInjection L1Loc Test embedTest
  evaluate schwartz complexInjection_apply realInjection_apply)
open Initial.ForcedStrip (Norms.Represents)
open Optical.CutTrace (size)

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ] {a b d B C : ℝ}

set_option maxHeartbeats 600000

def Bound (a : ℝ) (f : X → E) (B : ℝ) : Prop :=
  ∃ (ha : 0 ≤ a) (u : Hs.realSpace a 2 E), ‖u‖ ≤ B ∧ ⇑(Hs.realPhysical ha u) =ᵐ[volume] f

namespace Bound

variable {f g : X → E}

theorem nonneg (h : Bound a f B) : 0 ≤ B := by
  obtain ⟨_,u,hu,_⟩ := h
  exact (norm_nonneg u).trans hu

theorem mono (h : Bound a f B) (hB : B ≤ C) : Bound a f C := by
  obtain ⟨ha,u,hu,he⟩ := h
  exact ⟨ha,u,hu.trans hB,he⟩

theorem congr (h : Bound a f B) (he : f =ᵐ[volume] g) : Bound a g B := by
  obtain ⟨ha,u,hu,hf⟩ := h
  exact ⟨ha,u,hu,hf.trans he⟩

theorem mem (h : Bound a f B) : MemLp f 2 volume := by
  obtain ⟨_,_,_,hf⟩ := h
  exact (Lp.memLp _).ae_eq hf

theorem sum (ha : 0 ≤ a) {f : ι → X → E} {C : ι → ℝ}
    (h : ∀ i, Bound a (f i) (C i)) :
    Bound a (fun x => ∑ i, f i x) (∑ i, C i) := by
  have hh (i : ι) : ∃ u : Hs.realSpace a 2 E, ‖u‖ ≤ C i ∧
      ⇑(Hs.realPhysical ha u) =ᵐ[volume] f i := by
    obtain ⟨_,u,hu,he⟩ := h i
    exact ⟨u,hu,he⟩
  choose v hv he using hh
  refine ⟨ha,∑ i, v i,(norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hv i),?_⟩
  rw [map_sum]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => Hs.realPhysical ha (v i)),
    ae_all_iff.mpr he] with x hx hx'
  rw [hx,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hx' i

theorem of_size (ha : 0 ≤ a) (hB : 0 ≤ B) (u : L2Class 2 E) (hu : ⇑u =ᵐ[volume] f)
    (h : Sharp.Euclidean.realSize a u ≤ ENNReal.ofReal B) : Bound a f B := by
  have hm : u ∈ Set.range (Hs.realPhysical ha) := by
    rw [Sharp.Interpolation.mem_real_iff,Hs.mem_range_physical_iff]
    exact ⟨Sobolev.weighted_measurable a (Lp.aestronglyMeasurable _),h.trans_lt ENNReal.ofReal_lt_top⟩
  obtain ⟨v,rfl⟩ := hm
  rw [Sharp.Euclidean.realSize_physical,← ofReal_norm] at h
  exact ⟨ha,v,(ENNReal.ofReal_le_ofReal_iff hB).mp h,hu⟩

theorem scalar (h : Bound a f B) (b : OrthonormalBasis ι ℝ E) (i : ι) :
    Bound a (fun x => b.repr (f x) i) B := by
  obtain ⟨ha,u,hu,he⟩ := h
  let L : E →L[ℝ] ℝ := (EuclideanSpace.proj i).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap
  let v := Hs.realPhysical ha u
  let w := L.compLp v
  have hw : ⇑w =ᵐ[volume] fun x => b.repr (v x) i := L.coeFn_compLp v
  refine of_size ha ((norm_nonneg _).trans hu) w (hw.trans (he.fun_comp L)) ?_
  let B₀ := OrthonormalBasis.singleton Unit ℝ
  have h₀ : Sharp.Euclidean.component B₀ () w = Sharp.Euclidean.component b i v := by
    apply Lp.ext
    filter_upwards [Sharp.Euclidean.component_ae B₀ () w,Sharp.Euclidean.component_ae b i v,hw]
      with x h₁ h₂ h₃
    simp only [h₁,h₂,B₀,OrthonormalBasis.singleton_repr,h₃]
  refine le_trans ?_ ((Sharp.Euclidean.realSize_physical ha u).trans_le
    ((ofReal_norm u).symm.trans_le (ENNReal.ofReal_le_ofReal hu)))
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp
  rw [ENNReal.rpow_two,ENNReal.rpow_two,Sharp.Euclidean.realSize_sq B₀,
    Fintype.sum_unique,h₀,Sharp.Euclidean.realSize_sq b]
  exact Finset.single_le_sum (f := fun j =>
    Sharp.hSize a (FourierTransform.fourier (Sharp.Euclidean.component b j v) : L2Class 2 ℂ) ^ 2)
    (fun _ _ => bot_le) (Finset.mem_univ i)

end Bound
end Curvature.Optical.Massive.Arrays
