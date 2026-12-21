import Curvature.Einstein.State.Product.Rules

/-!
# Time regularity of products of spatial jets

For `st:fd029-3:jet-products`, expand in finite bases of the input
fibres. In every summand, pair the coefficient with one distinguished
slot in L². All remaining scalar factors act by multiplication from
the bounded side. The same choice works for every spatial derivative.
-/

open Filter MeasureTheory Set Module
open scoped BoundedContinuousFunction ContDiff Topology
noncomputable section

namespace Curvature.Einstein.Iteration

variable {ι : Type*} {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {I : Set ℝ} {k : ℕ∞} {Y : ∀ i, Field (F i)}

private theorem multiply_remaining (b : ∀ i, F i →L[ℝ] ℝ) (s : Finset ι)
    (hy : ∀ i, BoundedJets I k (Y i)) {u : Field V} (hu : L2Jets I k u) :
    L2Jets I k (fun t x => (∏ i ∈ s, b i (Y i t x)) • u t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty,one_smul] using hu
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,mul_smul]
    exact ih.bilinear ((ContinuousLinearMap.smulRightL ℝ (F i) V (b i)).flip) (hy i)

variable [Fintype ι] [Nonempty ι] {A : Field (ContinuousMultilinearMap ℝ F V)}

private theorem basis_term (b : ∀ i, F i →L[ℝ] ℝ) (v : ∀ i, F i)
    (ha : BoundedJets I k A) (hy : ∀ i, BoundedJets I k (Y i))
    (hl : ∀ i α, L2Path I k (jets α (Y i))) :
    L2Jets I k (fun t x => (∏ i, b i (Y i t x)) • A t x v) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  let L := ContinuousMultilinearMap.apply ℝ F V v
  let B := (ContinuousLinearMap.smulRightL ℝ (F i) V (b i)).comp L
  have hi : L2Jets I k (Y i) := ⟨(hy i).smooth,hl i⟩
  have h := multiply_remaining b (Finset.univ.erase i) hy (hi.bilinear B ha)
  apply h.congr
  intro t _ x
  change _ • (b i (Y i t x) • A t x v) = _
  rw [← mul_smul,Finset.prod_erase_mul _ _ (Finset.mem_univ _)]

variable [∀ i, FiniteDimensional ℝ (F i)]

/-- Nonempty finite families of arbitrary finite-dimensional real
normed input spaces, with any real normed target. No comparison
between the time order and the spatial order is needed. -/
theorem jet_products (hA : BoundedJets I k A) (hY : ∀ i, BoundedJets I k (Y i))
    (hl : ∀ i α, L2Path I k (jets α (Y i))) :
    (∀ t ∈ I, ContDiff ℝ ∞ (fun x => A t x (fun i => Y i t x))) ∧
    ∀ α, L2Path I k (jets α (fun t x => A t x (fun i => Y i t x))) := by
  classical
  let b := fun i => finBasis ℝ (F i)
  let J := ∀ i, Fin (finrank ℝ (F i))
  let v : J → ∀ i, F i := fun σ i => b i (σ i)
  let c : J → ∀ i, F i →L[ℝ] ℝ := fun σ i => ((b i).coord (σ i)).toContinuousLinearMap
  let u := fun (σ : J) t x => (∏ i, c σ i (Y i t x)) • A t x (v σ)
  have hc : ∀ σ ∈ (Finset.univ : Finset J), L2Jets I k (u σ) :=
    fun σ _ => basis_term (c σ) (v σ) hA hY hl
  apply (L2Jets.sum Finset.univ hc).congr
  intro t _ x
  let y := fun i => Y i t x
  have he : y = fun i => ∑ j, (b i).repr (y i) j • b i j :=
    funext fun i => ((b i).sum_repr _).symm
  change ∑ σ, u σ t x = (A t x).toMultilinearMap y
  conv_rhs => rw [he]
  rw [(A t x).toMultilinearMap.map_sum (fun i j => (b i).repr (y i) j • b i j)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact ((A t x).toMultilinearMap.map_smul_univ
    (fun i => (b i).repr (y i) (σ i)) (fun i => b i (σ i))).symm

end Curvature.Einstein.Iteration
