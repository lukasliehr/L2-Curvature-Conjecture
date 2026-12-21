import Curvature.Registration.Graph.Basic
import Curvature.Registration.ClockInverse
import Curvature.Geometry.TimeCut.Composition

/-!
# The clock and spatial coordinates have invertible differential

For `st:registration:graph-identities`, a vector in the kernel of the
clock and spatial coordinates has timelike-axis image. On the other
hand it is tangent to a spacelike leaf. The future axis also determines
the sign of the clock-normal pairing, using its preimage under dY.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf Model)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,Model)
local notation "B" => 𝓘(ℝ,Einstein.X)

def spaceProjection : Einstein.X →L[ℝ] X :=
  (ContinuousLinearMap.snd ℝ ℝ X).comp Einstein.spacetime.symm.toContinuousLinearMap

theorem projection_zero (v : Einstein.X) (hv : spaceProjection v = 0) :
    v = v 0 • axis 0 := by
  calc
    v = Einstein.spacetime (v 0,spaceProjection v) := (Einstein.spacetime.apply_symm_apply v).symm
    _ = Einstein.spacetime ((v 0) • ((1,0) : Model)) := by simp [hv,Prod.smul_mk]
    _ = _ := by rw [map_smul,Einstein.spacetime_time]

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {Y : M → Einstein.X}
    {G : Einstein.X → Chart.Form Einstein.X} {N₀ : Einstein.X → Einstein.X}
    {U₁ : Set Einstein.X} {p : M}

theorem clock_smooth (ht : SmoothScalar I t) : ContMDiff I 𝓘(ℝ,ℝ) ∞ t := by
  intro p
  have hp := mem_extChartAt_source (I := I) p
  obtain ⟨τ,D,hτ⟩ := ht p p hp
  have hd := (hτ.smooth.contDiffAt (hτ.isOpen.mem_nhds hτ.mem)).contMDiffAt
  apply (hd.comp p contMDiffAt_extChartAt).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := I) p,
    (continuousAt_extChartAt (I := I) p).preimage_mem_nhds (hτ.isOpen.mem_nhds hτ.mem)] with y hy hD
  exact (hτ.agrees _ hy hD).symm

theorem spatial_smooth (hY : ContMDiff I B ∞ Y) : ContMDiff I S ∞ (spatial Y) :=
  spaceProjection.contDiff.contMDiff.comp hY

theorem spatial_extensions (hY : HasChartExtensions I B Y) : HasChartExtensions I S (spatial Y) :=
  (chartExtensions_of_smooth spaceProjection.contDiff.contMDiff).comp hY

theorem coordinates_smooth (ht : SmoothScalar I t) (hY : ContMDiff I B ∞ Y) :
    ContMDiff I A ∞ (coordinates t Y) :=
  (clock_smooth ht).prodMk_space (spatial_smooth hY)

theorem projection_deriv {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {Z : M → V}
    (hZ : MDifferentiableAt I 𝓘(ℝ,V) Z p) (L : V →L[ℝ] W) (v : TangentSpace I p) :
    mvfderiv I (L ∘ Z) p v = L (mvfderiv I Z p v) := by
  have he := mfderiv_comp_apply p (L.differentiableAt.mdifferentiableAt) hZ v
  rw [mfderiv_eq_fderiv,L.fderiv] at he
  exact he

theorem spatial_deriv (hY : ContMDiff I B ∞ Y) (p : M) (v : TangentSpace I p) :
    mvfderiv I (spatial Y) p v = spaceProjection (mvfderiv I Y p v) :=
  projection_deriv (hY.mdifferentiable (by simp) p) spaceProjection v

theorem coordinates_deriv (ht : ContMDiff I 𝓘(ℝ,ℝ) 1 t) (hY : ContMDiff I B ∞ Y)
    (p : M) (v : TangentSpace I p) :
    mvfderiv I (coordinates t Y) p v = (mvfderiv I t p v,spaceProjection (mvfderiv I Y p v)) := by
  have hd : MDifferentiableAt I A (coordinates t Y) p :=
    (ht.prodMk_space ((spatial_smooth hY).of_le (by simp))).mdifferentiable one_ne_zero p
  exact Prod.ext (projection_deriv hd (ContinuousLinearMap.fst ℝ ℝ X) v).symm
    ((projection_deriv hd (ContinuousLinearMap.snd ℝ ℝ X) v).symm.trans (spatial_deriv hY p v))

namespace Physical
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold S ∞ N]
    {F : ℝ × N → M} {a b : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Physical I g J t F a b γ)

include h

theorem coordinates_invertible (hY : ContMDiff I B ∞ Y)
    (h₀ : FutureAxis G N₀ U₁) (hp : R1At I g t Y G N₀ U₁ p) :
    (mfderiv I A (coordinates t Y) p).IsInvertible := by
  let L := mvfderiv I (coordinates t Y) p
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro v hv
    have hh := (coordinates_deriv h.space.slab.clock hY p v).symm.trans hv
    have ht : mvfderiv I t p v = 0 := congrArg Prod.fst hh
    have hs : spaceProjection (mvfderiv I Y p v) = 0 := congrArg Prod.snd hh
    by_contra hn
    have hpos := h.space.slab.spatial_positive ht hn
    rw [hp.metric,projection_zero _ hs,map_smul (G (Y p)),smul_apply,map_smul,
      smul_eq_mul,smul_eq_mul,← mul_assoc,← sq] at hpos
    exact hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (h₀ _ hp.mem).1.le)
  letI := tangent_finite I p
  letI : T2Space (TangentSpace I p) := inferInstanceAs (T2Space E)
  have he : finrank ℝ (TangentSpace I p) = finrank ℝ Model := by
    simp [tangent_finrank,h.space.slab.dimension,Model,X,finrank_prod]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) he).mp hi
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

theorem denominator_pos (h₀ : FutureAxis G N₀ U₁) (hp : R1At I g t Y G N₀ U₁ p) :
    0 < -G (Y p) (pushedNormal I g t Y p) (axis 0) := by
  obtain ⟨v,hv⟩ := hp.invertible.surjective (axis 0)
  have ht : Timelike g v := by
    rw [Timelike,hp.metric,hv]
    exact (h₀ _ hp.mem).1
  have hd : 0 < mvfderiv I t p v := by
    rcases (h.space.slab.dt_ne_of_timelike ht).lt_or_gt with hn|hn
    · have hneg : Timelike g (-v) := by
        rw [Timelike,map_neg (g p),neg_apply,map_neg,neg_neg]
        exact ht
      have hh := (hp.future (-v) ⟨hneg,by rwa [map_neg,neg_pos]⟩).2
      rw [map_neg,hv,map_neg,neg_lt_zero] at hh
      exact (hh.not_ge (h₀ _ hp.mem).2.le).elim
    · exact hn
  rw [pushedNormal,← hv,← hp.metric,normal,map_smul (g p),smul_apply,
    h.space.slab.metric.gradient_pairing,smul_eq_mul,neg_mul,neg_neg]
  exact mul_pos (h.space.slab.lapse_pos _) hd

end Physical
end Curvature.Registration
