import Curvature.Terminal.InitialJets.Sums

/-!
# An estimate from universal expression lists

All ambient components in the adapted frame occur in the sum,
including normal derivative positions. The frame used for the proof
is chosen pointwise. Only continuous lengths are integrated.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Terminal.InitialJets

open Harmonic (X)
open Tensor Tensor.WeightedContractions
open DivCurl (TimeOrientation MaximalVacuum frame_nonempty)
open DivCurl.MaximalVacuum (slotNormals freeIndices slotEmbedding_free)
open Sequence.IntrinsicCover (r₀ S N)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "I" => 𝓘(ℝ,X)
universe u

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
    {M : Type u} {Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    [ChartedSpace X M] [ChartedSpace H Y] [FiniteDimensional ℝ F]
    [IsManifold I ∞ M] [IsManifold J ∞ Y]
    {g : BilinearField J Y} {j : M → Y} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := X) g j T o)
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    (hc : h.spatial.LengthComplete) {q : ℕ}

theorem pointwise (E : Expressions q)
    (he : ∀ τ, (E τ).value h.spatial (h.k_smooth Initial.basis).coarea = h.U q τ) (p : M) :
    h.WLength q p ≤ orderBound (h.inducedData hc) E p := by
  obtain ⟨e⟩ := frame_nonempty h.spatial h.spatial_dim p
  let f (i : Ordered q) := components (h.adapted e) 0 _ (h.W q p) (Fin.elim0,i)
  have heq : h.WLength q p ^ 2 = ∑ i, f i ^ 2 := by
    rw [MaximalVacuum.WLength,h.ambient.observerNorm_sq,
      h.ambient.observerSquared_ortho (h.unit p) (h.lorentz e) (h.adapted_zero e)]
    simp only [Index,Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0]
    rfl
  have hu (i : Ordered q) :
      |f i| ≤ majorant (h.inducedData hc) (E (slotNormals i)) p := by
    have hh := expression_le (h.inducedData hc) (x := p) e (E (slotNormals i)) (freeIndices i)
    change |components e.val 0 _ ((E (slotNormals i)).value h.spatial
      (h.k_smooth Initial.basis).coarea p) (Fin.elim0,freeIndices i)| ≤ _ at hh
    rw [he,h.U_components,slotEmbedding_free] at hh
    exact hh
  refine le_trans (b := ∑ i, |f i|) ?_ (Finset.sum_le_sum fun i _ => hu i)
  apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [heq]
  simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun i => |f i|) (fun _ _ => abs_nonneg _)

variable [mM : MeasurableSpace M] [BorelSpace M] {B ν : ℝ} {m : ℕ}

def total (E : ∀ q, Expressions q) (m : ℕ) (B : ℝ) (hv : 0 < ν) :=
  ∑ q ∈ Finset.range (m+1), orderCost (E q) * InitialProducts.constant m (r₀ B hv) S N B

include hc in
theorem total_bound (hm : 1 ≤ m) (hB : 0 ≤ B) (hv : 0 < ν)
    (hvol : ENNReal.ofReal ν ≤ volumeRadius h.spatial 1)
    (hlow : h.spatial.intrinsicSize (h.k_smooth Initial.basis).coarea 0 ≤ ENNReal.ofReal B)
    (hf : h.spatial.intrinsicSize (h.k_smooth Initial.basis).coarea m < ⊤)
    (E : ∀ q, Expressions q)
    (he : ∀ q τ, (E q τ).value h.spatial (h.k_smooth Initial.basis).coarea = h.U q τ) :
    (∑ q ∈ Finset.range (m+1), h.WSize b₀ q 2) ≤ ENNReal.ofReal (total E m B hv) *
      h.spatial.intrinsicSize (h.k_smooth Initial.basis).coarea m := by
  have heM : mM = borel M := BorelSpace.measurable_eq
  subst mM
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  let D := h.inducedData hc
  obtain ⟨Z,hZ⟩ := h.leaf_cover hc hB hv hvol hlow
  have hc' : 0 ≤ InitialProducts.constant m (r₀ B hv) S N B :=
    zero_le_one.trans (InitialProducts.one_le_constant _ _ _ _ _)
  rw [total,ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (orderCost_nonneg _) hc'),
    Finset.sum_mul]
  refine Finset.sum_le_sum fun q hq => ?_
  have hqm := Nat.le_of_lt_succ (Finset.mem_range.mp hq)
  rw [ENNReal.ofReal_mul (orderCost_nonneg _),mul_assoc]
  refine le_trans ?_ (orderBound_two D hZ hB hlow hm hf (E q) hqm)
  rw [MaximalVacuum.WSize,IsRiemannian.scalarLp_univ]
  refine eLpNorm_mono fun p => ?_
  rw [Real.norm_of_nonneg (show 0 ≤ h.WLength q p from Real.sqrt_nonneg _),
    Real.norm_of_nonneg (orderBound_nonneg _ _ _)]
  exact pointwise h hc (E q) (he q) p

end Curvature.Terminal.InitialJets
