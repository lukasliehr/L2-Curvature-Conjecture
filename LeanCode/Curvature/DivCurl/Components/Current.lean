import Curvature.DivCurl.Components.Transfer
import Curvature.DivCurl.Assembly.Norms

/-!
# The current in an arbitrary spatial orthonormal frame

For `lem:divcurl:spacetime`, one derivative hits each factor of the
contracted current. The second derivative term is commuted before the
trace constraint is used. All component bounds are then expressed in
the intrinsic lengths of the original maximal vacuum data.
-/

noncomputable section

open Module
open scoped Topology Manifold ContDiff

namespace Curvature.DivCurl

/-- The extra differentiated trace is zero after summing the first index. -/
private theorem derivative_trace_zero (k : Block) (W : FourArray Spatial)
    (hdiv : ∀ j l, ∑ i, W j i i l = 0) :
    (∑ i, ∑ j, ∑ l, k j l * W j i i l) = 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hdiv, mul_zero, Finset.sum_const_zero]

/-- Commuting the two derivatives gives the two negative covector actions.
Here `W i j a b` denotes `(∇²k)ᵢⱼₐᵦ`, with the outer direction first. -/
theorem current_divergence_identity (k : Block) (D : ThreeArray Spatial)
    (S W : FourArray Spatial)
    (hW : ∀ i j l, W i j i l - W j i i l =
      -(∑ p, S i j p i * k p l) - ∑ p, S i j p l * k i p)
    (hdiv : ∀ j l, ∑ i, W j i i l = 0) :
    (∑ i, ∑ j, ∑ l, (D i j l * D j i l + k j l * W i j i l)) =
      (∑ i, ∑ j, ∑ l, D i j l * D j i l) + commutatorTerm S k := by
  simp only [Finset.sum_add_distrib]
  congr 1
  rw [← sub_zero (∑ i, ∑ j, ∑ l, k j l * W i j i l), ← derivative_trace_zero k W hdiv]
  simp only [← Finset.sum_sub_distrib, ← mul_sub, hW, commutatorTerm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun l _ ↦ by ring

/-- The component inequality to insert into the divergence formula. -/
theorem ComponentEquations.divergence_lower {R : Components} {S : FourArray Spatial}
    {Ric k : Block} {D : ThreeArray Spatial} {scal : ℝ} (h : ComponentEquations R S Ric k D scal)
    (hk : k.IsSymm) (hS : PairSkew S) (hRic : Ric = spatialRicci S) (W : FourArray Spatial)
    (hW : ∀ i j l, W i j i l - W j i i l =
      -(∑ p, S i j p i * k p l) - ∑ p, S i j p l * k i p)
    (hdiv : ∀ j l, ∑ i, W j i i l = 0) :
    threeNorm D ^ 2 + 1 / 2 * blockNorm k ^ 4 ≤
      (∑ i, ∑ j, ∑ l, (D i j l * D j i l + k j l * W i j i l)) +
        5 / 8 * spacetimeNorm R ^ 2 := by
  rw [current_divergence_identity k D S W hW hdiv]
  exact sub_le_iff_le_add.mp (h.current_divergence_lower hk hS hRic)

namespace MaximalVacuum

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o) {p : M}

local notation "I" => 𝓘(ℝ, E)

/-- The order on the tensor slots is the same as the component array. -/
theorem dkArray_apply (b : Frame h.spatial p) (i j l : Spatial) :
    letI := tangent_finite I p
    h.dkArray b i j l =
      Tensor.covariantEquiv (TangentSpace I p) 3 (h.dkTensor p) ![b.val i, b.val j, b.val l] := by
  letI := tangent_finite I p
  change Tensor.components b.val 0 3 (h.dkTensor p) (Fin.elim0, ![i,j,l]) = _
  rw [Tensor.components_eq_evaluate, ← Tensor.covariant_apply]
  have he : b.val ∘ ![i,j,l] = ![b.val i, b.val j, b.val l] := by
    funext a
    fin_cases a <;> rfl
  rw [he]

/-- The ordered second covariant derivative of the same second form. -/
def ddkArray (b : Frame h.spatial p) : FourArray Spatial := fun i j k l ↦
  letI := tangent_finite I p
  Tensor.covariantEquiv (TangentSpace I p) 4
    (Tensor.covariantDerivative (finBasis ℝ E) h.spatial.toSmoothMetric h.dkTensor p)
    ![b.val i, b.val j, b.val k, b.val l]

theorem ddkArray_components (b : Frame h.spatial p) (i j k l : Spatial) :
    h.ddkArray b i j k l = Tensor.components b.val 0 4
      (Tensor.covariantDerivative (finBasis ℝ E) h.spatial.toSmoothMetric h.dkTensor p)
      (Fin.elim0, ![i,j,k,l]) := by
  letI := tangent_finite I p
  rw [ddkArray, Tensor.components_eq_evaluate, ← Tensor.covariant_apply]
  have he : b.val ∘ ![i,j,k,l] = ![b.val i, b.val j, b.val k, b.val l] := by
    funext a
    fin_cases a <;> rfl
  rw [he]

theorem current_length_bound (b : Frame h.spatial p) (v : TangentSpace I p)
    (hv : ∀ i, inducedField I J j g p v (b.val i) = current (h.kBlock b) (h.dkArray b) i) :
    Real.sqrt (inducedField I J j g p v v) ≤ h.kLength p * h.dkLength p := by
  have he (i : Spatial) : b.val.repr v i = current (h.kBlock b) (h.dkArray b) i :=
    (b.property.coord v i).symm.trans (hv i)
  have he' : inducedField I J j g p v v = ∑ i, (b.val.repr v i) ^ 2 :=
    b.property.squared v
  rw [he', h.kLength_frame b, h.dkLength_frame b]
  simp_rw [he]
  exact current_bound _ _

theorem spatial_pairSkew (b : Frame h.spatial p) : PairSkew (curvature h.spatial b) :=
  ⟨fun _ _ _ _ ↦ h.spatial.four_swap_first _ _ _ _,
    fun _ _ _ _ ↦ h.spatial.four_swap_last _ _ _ _⟩

/-- Already in the original tangent spaces, record the ordered components
and the exact norm identity using intrinsic lengths. -/
theorem component_conclusions (b : Frame h.spatial p)
    (heq : ComponentEquations (h.ambientArray b) (curvature h.spatial b) (ricci h.spatial b)
      (h.kBlock b) (h.dkArray b) (h.spatial.scalar p)) :
    let R := h.ambientArray b
    let B := h.kBlock b
    let E₀ := ricci h.spatial b - square B
    let C := codazzi (h.dkArray b)
    (∀ l, divergence (h.dkArray b) l = 0) ∧ h.spatial.scalar p = h.kLength p ^ 2 ∧
    (∀ j l : Spatial, R 0 j.succ 0 l.succ = E₀ j l) ∧
    (∀ i j l : Spatial, R i.succ j.succ l.succ 0 = -C i j l) ∧
    (∀ i j a l : Spatial, R i.succ j.succ a.succ l.succ =
      curvature h.spatial b i j a l + B i a * B j l - B i l * B j a) ∧
    h.ambientLength p ^ 2 = 4 * blockNorm E₀ ^ 2 + 4 * threeNorm C ^ 2 +
      spatialNorm (spatialBlock R) ^ 2 ∧
    blockNorm E₀ ≤ h.ambientLength p ∧ threeNorm C ≤ h.ambientLength p := by
  rw [h.kLength_frame b, h.ambientLength_frame b]
  exact ⟨heq.divergence, heq.scalar, heq.electric, heq.singleNormal, heq.gauss,
    heq.norm_sq, heq.norm_bounds⟩

/-- The two differential inputs are the covariant commutator and the
derivative of the divergence constraint. The last scalar is the trace
computed by the covariant product rule. -/
theorem current_divergence_bound_of_components (b : Frame h.spatial p)
    (heq : ComponentEquations (h.ambientArray b) (curvature h.spatial b) (ricci h.spatial b)
      (h.kBlock b) (h.dkArray b) (h.spatial.scalar p))
    (hk : (h.kBlock b).IsSymm)
    (hW : ∀ i j l, h.ddkArray b i j i l - h.ddkArray b j i i l =
      -(∑ a, curvature h.spatial b i j a i * h.kBlock b a l) -
        ∑ a, curvature h.spatial b i j a l * h.kBlock b i a)
    (hdiv : ∀ j l, ∑ i, h.ddkArray b j i i l = 0) (a : ℝ)
    (ha : a = ∑ i, ∑ j, ∑ l, (h.dkArray b i j l * h.dkArray b j i l +
      h.kBlock b j l * h.ddkArray b i j i l)) :
    h.dkLength p ^ 2 + 1 / 2 * h.kLength p ^ 4 ≤
      a + 5 / 8 * h.ambientLength p ^ 2 := by
  rw [ha, h.dkLength_frame b, h.kLength_frame b, h.ambientLength_frame b]
  exact heq.divergence_lower hk (h.spatial_pairSkew b) (traces h.spatial b).1 _ hW hdiv

end MaximalVacuum
end Curvature.DivCurl
