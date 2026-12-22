import Curvature.ReferenceLapse.NormalEquation.Leaf

/-!
# The momentum constraint on the leaves

For `st:fd154-1:normal-equation`. On a set with unique differentials where the ambient Ricci tensor
and the mean curvature vanish, the contracted Codazzi identity gives zero divergence of the second
form. Its intrinsic form follows in a representing chart.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.NormalFoliation.Block
open Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U S : Set (ℝ × E)} {n : ℝ × E → ℝ} {h : ℝ × E → Form E}
    {g : ℝ × E → Form (ℝ × E)} {z : ℝ × E} (B : Block U n h g)
include B

/-- The momentum constraint for the maximal slices of a vacuum block. -/
theorem momentum_on (hS : S ⊆ U) (hu : UniqueDiffOn ℝ S) (hv : ∀ y ∈ S, ricci g y = 0)
    (hH : ∀ y ∈ S, mean h (k n g) y = 0) (hz : z ∈ S) (v : E) :
    (B.hypersurface z.1).divergence z.2 v = 0 := by
  let s := B.hypersurface z.1
  have hx : z.2 ∈ s.U := hS hz
  obtain ⟨b,hb⟩ := exists_ortho_frame (B := (h z).toBilinForm) (B.spatial_symm (hS hz))
    (B.spacelike _ (hS hz)) rfl
  have hm : s.mean =ᶠ[𝓝 z.2] slice (mean h (k n g)) z.1 := by
    filter_upwards [s.metric.isOpen.mem_nhds hx] with y hy
    exact B.hypersurface_mean (z := (z.1,y)) hy
  have hd : fderiv ℝ s.mean z.2 = 0 := by
    have hs := (B.mean_smooth.contDiffAt (B.isOpen.mem_nhds (hS hz))).differentiableAt (by simp)
    rw [hm.fderiv_eq,slice_derivative hs,fderiv_zero_on (hu z hz) hz hs hH,
      ContinuousLinearMap.zero_comp]
  have he := s.momentum hx b hb v
  rw [hd,B.hypersurface_ricci,hv z hz] at he
  simpa using he

end Curvature.NormalFoliation.Block

namespace Curvature.ReferenceLapse.NormalEquation.Represents
open Atlas (coordinateBasis differential coefficients)
open Chart (Form)
open Harmonic (X)
open NormalFoliation (k slice)
open Hypersurface (Slice)

local notation "I" => 𝓘(ℝ,X)
local notation "𝔹" => Initial.basis

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {G K : BilinearField I M} {χ : OpenPartialHomeomorph M X} {x : M} {t : ℝ}
    {U S : Set (ℝ × X)} {n : ℝ × X → ℝ} {h : ℝ × X → Form X} {g : ℝ × X → Form (ℝ × X)}
    (r : Represents n h g χ t G K x) (hG : IsRiemannian I G)
    (hK : Tensor.RegularOn 𝔹 ∞ (Tensor.ofFormField K) univ)
    (B : NormalFoliation.Block U n h g) (hz : (t,χ x) ∈ U)

private theorem left_slot (A : Form X) (v w : X) :
    (∑ i, (𝔹).dualBasis i v * A ((𝔹) i) w) = A v w := by
  conv_rhs => rw [← (𝔹).sum_repr v]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Basis.dualBasis_apply]

private theorem right_slot (A : Form X) (v w : X) :
    (∑ i, (𝔹).dualBasis i w * A v ((𝔹) i)) = A v w := by
  conv_rhs => rw [← (𝔹).sum_repr w]
  simp only [map_sum,map_smul,smul_eq_mul,Basis.dualBasis_apply]

include r hK B hz

theorem derivative_entry (a i l : Fin 3) :
    Tensor.components (coordinateBasis r.atlas r.source 𝔹) 0 3
      (Tensor.covariantDerivative 𝔹 hG.toSmoothMetric (Tensor.ofFormField K) x)
      (Fin.elim0,![a,i,l]) =
      (B.hypersurface t).db (χ x) ((𝔹) a) ((𝔹) i) ((𝔹) l) := by
  let s := B.hypersurface t
  have hx : χ x ∈ s.U := hz
  have hb : s.b =ᶠ[𝓝 (χ x)] coefficients χ K := by
    filter_upwards [s.metric.isOpen.mem_nhds hx,r.second] with y hy he
    exact (B.hypersurface_b (z := (t,y)) hy).trans he
  have he (Q : Fin 2 → Fin 3) :
      Tensor.inChart 𝔹 χ (Tensor.ofFormField K) Fin.elim0 Q =ᶠ[𝓝 (χ x)]
        fun y => s.b y ((𝔹) (Q 0)) ((𝔹) (Q 1)) := by
    filter_upwards [χ.open_target.mem_nhds (χ.map_source r.source),hb] with y hy he
    rw [Tensor.inChart_ofFormField 𝔹 r.atlas K _ _ hy,he]
  have hd := ((s.smooth_b.contDiffAt
    (s.metric.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hD := (Chart.hasFDerivAt_eval (Chart.hasFDerivAt_eval hd ((𝔹) i)) ((𝔹) l)).fderiv
  have ht : Fin.tail ![a,i,l] = ![i,l] := by ext k; fin_cases k <;> rfl
  have hΓ : Chart.christoffel (coefficients χ G) (χ x) = Chart.christoffel s.h (χ x) := by
    unfold Chart.christoffel
    rw [← r.metric.eq_of_nhds,← r.metric.fderiv_eq]
    rfl
  rw [← Tensor.inChart_apply 𝔹 r.atlas r.source,
    Tensor.covariantDerivative_inChart hG.toSmoothMetric r.atlas r.source isOpen_univ
      (mem_univ _) hK Fin.elim0 ![a,i,l],ht,Tensor.covarAt_apply,
    (he ![i,l]).fderiv_eq (𝕜 := ℝ),hΓ]
  change fderiv ℝ (fun y => s.b y ((𝔹) i) ((𝔹) l)) (χ x) ((𝔹) a) + _ - _ = _
  rw [hD]
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero,Fin.sum_univ_two,
    (he _).eq_of_nhds,Function.update_self,Function.update_of_ne (show (0:Fin 2) ≠ 1 by decide),
    Function.update_of_ne (show (1:Fin 2) ≠ 0 by decide),ContinuousLinearMap.flip_apply,
    left_slot,right_slot,Slice.db,sub_add_eq_sub_sub]
  rfl

/-- The intrinsic divergence of the second form is the one of the slice. -/
theorem second_divergence (hd : ∀ v, (B.hypersurface t).divergence (χ x) v = 0) :
    Initial.divergence hG K x = 0 := by
  let s := B.hypersurface t
  let b := coordinateBasis r.atlas r.source 𝔹
  have hx : χ x ∈ s.U := hz
  have he : Initial.inverseGram hG b = (Chart.gram (s.h (χ x)) 𝔹)⁻¹ := by
    rw [Initial.inverseGram,hG.gram_in_chart r.atlas r.source]
    exact congrArg (fun A => (Chart.gram A 𝔹)⁻¹) r.metric.eq_of_nhds.symm
  apply b.ext
  intro i
  have hv := hd ((𝔹) i)
  rw [s.divergence_coordinates 𝔹 hx] at hv
  rw [Initial.divergence_components _ _ b,he,LinearMap.zero_apply,← hv,Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  rw [s.metric.inverse_gram_symm hx 𝔹 l a,r.derivative_entry hG hK B hz,s.db_symm hx _ ((𝔹) i)]

omit hz in
/-- The momentum constraint on a leaf of a vacuum slab with zero mean curvature. -/
theorem momentum (hS : S ⊆ U) (hu : UniqueDiffOn ℝ S) (hv : ∀ y ∈ S, Chart.ricci g y = 0)
    (hH : ∀ y ∈ S, NormalFoliation.mean h (k n g) y = 0) (hz : (t,χ x) ∈ S) :
    Initial.divergence hG K x = 0 := by
  have h := B.momentum_on hS hu hv hH hz
  exact r.second_divergence hG hK B (hS hz) h

end Curvature.ReferenceLapse.NormalEquation.Represents
