import Curvature.Introduction.Size.Jets
import Curvature.Introduction.Background

/-!
# The intrinsic extended L² norm

The contraction for `st:zp-s001:initial-size` is the fibre metric
pairing. The formula below applies in any basis, including the empty
tuple of slots. The integral is taken on the entire manifold.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature
open Tensor Atlas
open Harmonic (X volumeMeasure)

private theorem smooth_product {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (s : Finset α) (f : α → E → ℝ) (hf : ∀ i, ContDiffAt ℝ ∞ (f i) x) :
    ContDiffAt ℝ ∞ (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiffAt_const
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a).mul ih

namespace IsRiemannian
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g)
    {p : M} {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem covariant_square (b : Basis ι ℝ (TangentSpace I p)) (T : Tensor (TangentSpace I p) 0 q) :
    hg.tensorNorm T ^ 2 =
      ∑ i : Fin q → ι, ∑ j : Fin q → ι,
        components b 0 q T (Fin.elim0,i) * components b 0 q T (Fin.elim0,j) *
          ∏ a, Initial.inverseGram hg b (i a) (j a) := by
  rw [Bochner.tensorNorm_sq, metricPair_components b _ (hg.symm p)]
  simp only [Tensor.Index,Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0,
    Finset.univ_eq_empty,Finset.prod_empty,one_mul,Initial.inverseGram]

theorem covariant_square_ortho (b : Basis ι ℝ (TangentSpace I p))
    (hb : Observer.OrthoFrame (g p).toBilinForm b) (T : Tensor (TangentSpace I p) 0 q) :
    hg.tensorNorm T ^ 2 = ∑ i : Fin q → ι, components b 0 q T (Fin.elim0,i) ^ 2 := by
  have he (i j) : hg.flat p (b i) (b j) = if i = j then 1 else 0 := hb i j
  rw [Bochner.tensorNorm_sq,metricPair_ortho he]
  simp only [Tensor.Index,Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0,sq]

theorem scalar_square (T : Tensor (TangentSpace I p) 0 0) :
    hg.tensorNorm T ^ 2 = scalarEquiv _ T ^ 2 := by
  obtain ⟨b,hb⟩ := hg.exists_ortho p
  rw [hg.covariant_square_ortho b hb,Fintype.sum_subsingleton _ Fin.elim0,scalar_component]

theorem smooth_tensor_square {b : Basis ι ℝ X} {F : Field X M 0 q}
    (hF : Coarea.RegularTensor I b ∞ F) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun p => hg.tensorNorm (F p) ^ 2) := by
  intro a
  let χ := chartAt X a
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) a
  have ha := mem_chart_source X a
  have hx := χ.map_source ha
  let U := (extChartAt I a).target
  let A (y : X) := Chart.gram (coefficients χ g y) b
  let c (i : Fin q → ι) := inChart b χ F Fin.elim0 i
  have hc (i) : ContDiffAt ℝ ∞ (c i) (χ a) := by
    obtain ⟨f,V,ho,hm,hs,he⟩ := hF a _ (mem_extChartAt_target _) Fin.elim0 i
    apply (hs.contDiffAt (ho.mem_nhds hm)).congr_of_eventuallyEq
    have hu : U ∈ 𝓝 (χ a) := (isOpen_extChartAt_target a).mem_nhds (mem_extChartAt_target _)
    filter_upwards [hu,ho.mem_nhds hm] with y hy hv
    exact (Coarea.tensorEntry_eq_inChart b F a _ _ hy).symm.trans (he ⟨hy,hv⟩).symm
  let Q := fun y => ∑ i, ∑ j, c i y * c j y * ∏ l, (A y)⁻¹ (i l) (j l)
  have hQ : ContDiffAt ℝ ∞ Q (χ a) := by
    refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      ((hc i).mul (hc j)).mul (smooth_product _ (fun l y => (A y)⁻¹ (i l) (j l)) fun l => ?_)
    exact ((hg.chart_metric hχ).smooth_inverse_entry b _ _).contDiffAt (χ.open_target.mem_nhds hx)
  apply (hQ.contMDiffAt.comp a (contMDiffAt_of_mem_maximalAtlas hχ ha)).congr_of_eventuallyEq
  filter_upwards [χ.open_source.mem_nhds ha] with p hp
  rw [hg.covariant_square (coordinateBasis hχ hp b)]
  simp only [Function.comp_apply,Q,c,A,χ,inChart_apply b hχ hp,Initial.inverseGram,
    hg.gram_in_chart hχ hp]

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- Whole-space size, allowed to be infinite. -/
def tensorL2 (F : Field X M 0 q) : ℝ≥0∞ :=
  eLpNorm (fun x => hg.tensorNorm (F x)) 2 (volumeMeasure hg)

theorem tensorL2_formula (F : Field X M 0 q) :
    hg.tensorL2 F = (∫⁻ x, ENNReal.ofReal (hg.tensorNorm (F x) ^ 2) ∂volumeMeasure hg) ^
      (1/2:ℝ) := by
  simpa only [tensorL2,Nat.cast_ofNat,sq_abs] using
    Introduction.natural_size (volumeMeasure hg) (fun x => hg.tensorNorm (F x))
      (show (2:ℕ) ≠ 0 by decide)

theorem tensorL2_scalar (F : Field X M 0 0) :
    hg.tensorL2 F = (∫⁻ x, ENNReal.ofReal (scalarEquiv _ (F x) ^ 2) ∂volumeMeasure hg) ^
      (1/2:ℝ) := by
  simp_rw [hg.tensorL2_formula,hg.scalar_square]

theorem tensorL2_ricci :
    hg.tensorL2 (hg.ricciJetTensor 0) = Harmonic.ricciSize hg univ := by
  rw [Harmonic.ricciSize, Measure.restrict_univ]
  rfl

end IsRiemannian

namespace MaximalSlab
open Temporal (Leaf)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold A ∞ M] {g : BilinearField A M}
    {J : Time.Domain} {t : M → ℝ} {a b : ℝ} {o : DivCurl.TimeOrientation A g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (h : MaximalSlab g J t a b o)

attribute [local instance] levelCountable

theorem spatialSize_two (s : J) {q : ℕ} (F : Field X (Leaf J t s) 0 q) :
    h.spatialSize s F 2 = (h.level s).spatial.tensorL2 F := rfl

end MaximalSlab
end Curvature
