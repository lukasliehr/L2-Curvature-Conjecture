import Curvature.Measure.Coarea.Gradient
import Curvature.Optical.PhaseSlab.Screen
import Curvature.Sequence.Bundle.Norm.Pair

/-!
# Observer lengths on a normal slab

For `st:fm136-1:optical-slab`. The positive metric `h = g + 2T♭⊗T♭` gives every covariant tensor
with real or complex values its length as a square sum over an orthonormal frame, independently of
the frame. On tensor powers and complex tensors this is the metric norm of `Tensor.metricNorm`
and `Tensor.complexMetricNorm`. On slice vectors h is the slice metric.
-/

open Filter Set Module
open scoped ContDiff Manifold Topology ComplexConjugate
noncomputable section

namespace Curvature.Optical.PhaseSlab

open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)
open Observer (OrthoFrame)
open Sequence.Bundle (formNorm formPair formNorm_sq formNorm_independent formPair_independent
  formPair_apply formPair_self formNorm_nonneg formNorm_eq_zero)

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    (D : NormalSlab J E M) {p : ℝ × M} {r : ℕ}

/-- The observer metric `h = g + 2T♭⊗T♭`. -/
def observer (p : ℝ × M) : Form (ℝ × E) :=
  D.metric p + (2:ℝ) • (D.metric p (D.T p)).smulRight (D.metric p (D.T p))

theorem observer_apply (X Y : ℝ × E) : observer D p X Y =
    D.metric p X Y + 2 * (D.metric p (D.T p) X * D.metric p (D.T p) Y) := rfl

section Slab

variable (hp : p.1 ∈ J.carrier)
include hp

theorem T_pair (X : ℝ × E) : D.metric p (D.T p) X = -(D.n p * X.1) := by
  have hn := (D.positive p.1 hp p.2).ne'
  have h : D.slice p (D.T p).2 X.2 = 0 := by
    change D.slice p 0 X.2 = 0
    rw [map_zero]
    rfl
  rw [metric_slice,h]
  change -(D.n p)^2 * (D.n p)⁻¹ * X.1 + 0 = _
  field_simp
  ring

/-- `h = n²dt² + g_t`. -/
theorem observer_split (X Y : ℝ × E) :
    observer D p X Y = (D.n p)^2 * X.1 * Y.1 + D.slice p X.2 Y.2 := by
  rw [observer_apply,T_pair D hp,T_pair D hp,metric_slice]
  ring

/-- On slice vectors the observer metric is the slice metric. -/
theorem observer_slice (v w : E) : observer D p (0,v) (0,w) = D.slice p v w := by
  rw [observer_split D hp]
  ring

theorem slice_symm (v w : E) : D.slice p v w = D.slice p w v := (D.riemannian p.1 hp).symm p.2 v w

theorem slice_pos {v : E} (hv : v ≠ 0) : 0 < D.slice p v v :=
  (D.riemannian p.1 hp).positive p.2 v hv

theorem observer_symm (X Y : ℝ × E) : observer D p X Y = observer D p Y X := by
  rw [observer_split D hp,observer_split D hp,slice_symm D hp]
  ring

theorem observer_pos {X : ℝ × E} (hX : X ≠ 0) : 0 < observer D p X X := by
  have hn : 0 < D.n p := D.positive p.1 hp p.2
  rw [observer_split D hp,mul_assoc,← sq]
  by_cases h : X.2 = 0
  · have h1 : X.1 ≠ 0 := fun h1 => hX (Prod.ext h1 h)
    rw [h,map_zero,add_zero]
    positivity
  · have := slice_pos D hp h
    positivity

/-- Every slice has an orthonormal frame at a point. -/
theorem exists_slice_frame : ∃ c : Basis (Fin 3) ℝ E, OrthoFrame (D.slice p).toBilinForm c :=
  exists_ortho_frame (B := (D.slice p).toBilinForm) (slice_symm D hp)
    (fun _ h => slice_pos D hp h) D.dimension

/-- A slice frame extends by T to an orthonormal frame for the observer metric. -/
theorem adapted_frame {c : Basis (Fin 3) ℝ E} (hc : OrthoFrame (D.slice p).toBilinForm c) :
    ∃ b : Basis (Fin 4) ℝ (ℝ × E), b 0 = D.T p ∧ (∀ i : Fin 3, b i.succ = ((0:ℝ),c i)) ∧
      OrthoFrame (observer D p).toBilinForm b := by
  have hn := (D.positive p.1 hp p.2).ne'
  let v : Fin 4 → ℝ × E := Fin.cons (D.T p) fun i => ((0:ℝ),c i)
  have hc' (i j) : D.slice p (c i) (c j) = if i = j then 1 else 0 := hc i j
  have hT (Y : ℝ × E) : observer D p (D.T p) Y = D.n p * Y.1 := by
    have h : D.slice p (D.T p).2 Y.2 = 0 := by
      change D.slice p 0 Y.2 = 0
      rw [map_zero]
      rfl
    rw [observer_split D hp,h]
    change (D.n p)^2 * (D.n p)⁻¹ * Y.1 + 0 = _
    field_simp
    ring
  have ho (i j) : observer D p (v i) (v j) = if i = j then 1 else 0 := by
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · change observer D p (D.T p) (D.T p) = _
      rw [hT,if_pos rfl]
      exact mul_inv_cancel₀ hn
    · change observer D p (D.T p) (0,c j) = _
      rw [hT,mul_zero,if_neg (Fin.succ_ne_zero j).symm]
    · change observer D p (0,c i) (D.T p) = _
      rw [observer_symm D hp,hT,mul_zero,if_neg (Fin.succ_ne_zero i)]
    · change observer D p (0,c i) (0,c j) = _
      rw [observer_slice D hp,hc']
      simp only [Fin.succ_inj]
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hz : observer D p (∑ j, a j • v j) (v i) = a i := by
      rw [map_sum,sum_apply]
      simp only [map_smul,smul_apply,ho,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
        Finset.mem_univ,if_true]
    rw [ha,map_zero] at hz
    exact hz.symm
  have hd : Fintype.card (Fin 4) = finrank ℝ (ℝ × E) := by
    rw [finrank_prod,finrank_self,D.dimension,Fintype.card_fin]
  let b := basisOfLinearIndependentOfCardEqFinrank hli hd
  have hb (i) : b i = v i := by rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  exact ⟨b,hb 0,fun i => hb i.succ,fun i j => by rw [hb,hb]; exact ho i j⟩

theorem exists_observer_frame : ∃ b : Basis (Fin 4) ℝ (ℝ × E),
    OrthoFrame (observer D p).toBilinForm b := by
  obtain ⟨c,hc⟩ := exists_slice_frame D hp
  obtain ⟨b,-,-,hb⟩ := adapted_frame D hp hc
  exact ⟨b,hb⟩

/-- Lowering with the observer metric, whose inverse is the dual metric. -/
def flat : (ℝ × E) ≃ₗ[ℝ] Dual ℝ (ℝ × E) :=
  (observer D p).toBilinForm.toDual
    ⟨fun X hX => by_contra fun h => (observer_pos D hp h).ne' (hX X),
      fun X hX => by_contra fun h => (observer_pos D hp h).ne' (hX X)⟩

theorem flat_apply (X Y : ℝ × E) : flat D hp X Y = observer D p X Y := rfl

end Slab

open Classical in
/-- A frame at every point, orthonormal for the observer metric at the points of the slab. -/
def observerBasis (p : ℝ × M) : Basis (Fin 4) ℝ (ℝ × E) :=
  if h : p.1 ∈ J.carrier then (exists_observer_frame D h).choose else
    (finBasisOfFinrankEq ℝ (ℝ × E) (by rw [finrank_prod,finrank_self,D.dimension]))

theorem observerBasis_ortho (hp : p.1 ∈ J.carrier) :
    OrthoFrame (observer D p).toBilinForm (observerBasis D p) := by
  rw [observerBasis,dif_pos hp]
  exact (exists_observer_frame D hp).choose_spec

section Length

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The observer length of a covariant tensor with values in a Hilbert space, in particular with
real or complex values. -/
def size (p : ℝ × M) (F : (ℝ × E) [×r]→L[ℝ] V) : ℝ :=
  formNorm (observerBasis D p) F.toMultilinearMap

/-- The observer inner product. For complex values this is the real part of the Hermitian one. -/
def pair (p : ℝ × M) (F G : (ℝ × E) [×r]→L[ℝ] V) : ℝ :=
  formPair (observerBasis D p) F.toMultilinearMap G.toMultilinearMap

theorem size_nonneg (F : (ℝ × E) [×r]→L[ℝ] V) : 0 ≤ size D p F := formNorm_nonneg _

theorem size_eq_zero (F : (ℝ × E) [×r]→L[ℝ] V) : size D p F = 0 ↔ F = 0 :=
  (formNorm_eq_zero _).trans
    ⟨fun h => ContinuousMultilinearMap.toMultilinearMap_injective h,fun h => by rw [h]; rfl⟩

theorem size_add (F G : (ℝ × E) [×r]→L[ℝ] V) : size D p (F + G) ≤ size D p F + size D p G :=
  norm_add_le (Sequence.Bundle.values _ F.toMultilinearMap)
    (Sequence.Bundle.values _ G.toMultilinearMap)

theorem size_smul (c : ℝ) (F : (ℝ × E) [×r]→L[ℝ] V) : size D p (c • F) = |c| * size D p F := by
  rw [← Real.norm_eq_abs]
  exact norm_smul c (Sequence.Bundle.values (observerBasis D p) F.toMultilinearMap)

theorem size_neg (F : (ℝ × E) [×r]→L[ℝ] V) : size D p (-F) = size D p F :=
  norm_neg (Sequence.Bundle.values (observerBasis D p) F.toMultilinearMap)

theorem pair_self (F : (ℝ × E) [×r]→L[ℝ] V) : pair D p F F = size D p F ^ 2 := formPair_self _

theorem pair_le (F G : (ℝ × E) [×r]→L[ℝ] V) : |pair D p F G| ≤ size D p F * size D p G :=
  Sequence.Bundle.formPair_bound _ _

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ (ℝ × E)}
    (hp : p.1 ∈ J.carrier) (hb : OrthoFrame (observer D p).toBilinForm b)
include hp hb

/-- The length is the square sum over any orthonormal frame of the observer metric. -/
theorem size_sq (F : (ℝ × E) [×r]→L[ℝ] V) :
    size D p F ^ 2 = ∑ I : Fin r → ι, ‖F fun i => b (I i)‖ ^ 2 := by
  rw [size,formNorm_independent (observerBasis_ortho D hp) hb,formNorm_sq]
  rfl

theorem pair_eq (F G : (ℝ × E) [×r]→L[ℝ] V) :
    pair D p F G = ∑ I : Fin r → ι, inner ℝ (F fun i => b (I i)) (G fun i => b (I i)) := by
  rw [pair,formPair_independent (observerBasis_ortho D hp) hb,formPair_apply]
  rfl

end Length

/-- The Hermitian observer product, linear in the first argument. -/
def hermitian (p : ℝ × M) (F G : (ℝ × E) [×r]→L[ℝ] ℂ) : ℂ :=
  ∑ I : Fin r → Fin 4, F (fun i => observerBasis D p (I i)) *
    conj (G fun i => observerBasis D p (I i))

theorem hermitian_re (F G : (ℝ × E) [×r]→L[ℝ] ℂ) : (hermitian D p F G).re = pair D p F G := by
  rw [hermitian,pair,formPair_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  change _ = inner ℝ (F fun i => observerBasis D p (I i)) (G fun i => observerBasis D p (I i))
  rw [Complex.inner,Complex.mul_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.conj_re,Complex.conj_im]
  ring

/-- The length of a vector in the observer metric. -/
def vsize (p : ℝ × M) (X : ℝ × E) : ℝ := √(observer D p X X)

theorem vsize_sq (hp : p.1 ∈ J.carrier) (X : ℝ × E) : vsize D p X ^ 2 = observer D p X X := by
  refine Real.sq_sqrt ?_
  by_cases h : X = 0
  · rw [h,map_zero]
  · exact (observer_pos D hp h).le

/-- The length of a slice vector is its length for the slice metric. -/
theorem vsize_slice (hp : p.1 ∈ J.carrier) (v : E) : vsize D p (0,v) = D.length p v := by
  rw [vsize,observer_slice D hp]
  rfl

/-- The length of a vector is the length of the covector which it represents. -/
theorem vsize_flat (hp : p.1 ∈ J.carrier) (X : ℝ × E) :
    vsize D p X = size D p (one (observer D p X)) := by
  have hb := observerBasis_ortho D hp
  refine (sq_eq_sq₀ (show 0 ≤ vsize D p X from Real.sqrt_nonneg _) (size_nonneg D _)).mp ?_
  rw [vsize_sq D hp,size_sq D hp hb,
    ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 4)).symm]
  refine (hb.squared X).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [← hb.coord X i,Real.norm_eq_abs,sq_abs]
  rfl

/-! ### Agreement with the metric norms of mixed tensors -/

section Mixed

open Tensor

variable (hp : p.1 ∈ J.carrier)

private theorem flat_ortho (i j : Fin 4) :
    flat D hp (observerBasis D p i) (observerBasis D p j) = if i = j then 1 else 0 :=
  observerBasis_ortho D hp i j

/-- For the covariant tensors of `Tensor` this is the metric norm of the observer metric. -/
theorem metricNorm_eq (F : Tensor (ℝ × E) 0 r) : metricNorm (flat D hp) F =
    formNorm (observerBasis D p) (covariantEquiv (ℝ × E) r F) := by
  refine (sq_eq_sq₀ (show 0 ≤ metricNorm (flat D hp) F from Real.sqrt_nonneg _)
    (formNorm_nonneg _)).mp ?_
  have h0 : 0 ≤ metricPair (flat D hp) 0 r F F := by
    rw [metricPair_ortho (flat_ortho D hp)]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [metricNorm,Real.sq_sqrt h0,metricPair_ortho (flat_ortho D hp),formNorm_sq]
  simp only [Index,Fintype.sum_prod_type,Fintype.sum_unique,components_eq_evaluate,
    ← covariant_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Real.norm_eq_abs,sq_abs,sq]

/-- A complex covariant tensor as a complex-valued form. -/
def complexForm (F : ComplexTensor (ℝ × E) 0 r) : MultilinearMap ℝ (fun _ : Fin r => ℝ × E) ℂ :=
  Complex.ofRealCLM.toLinearMap.compMultilinearMap (covariantEquiv (ℝ × E) r F.1) +
    ((Complex.I : ℂ) • Complex.ofRealCLM.toLinearMap).compMultilinearMap
      (covariantEquiv (ℝ × E) r F.2)

/-- The Hermitian extension to complex covariant tensors. -/
theorem complexNorm_eq (F : ComplexTensor (ℝ × E) 0 r) : complexMetricNorm (flat D hp) F =
    formNorm (observerBasis D p) (complexForm F) := by
  refine (sq_eq_sq₀ (show 0 ≤ complexMetricNorm (flat D hp) F from Real.sqrt_nonneg _)
    (formNorm_nonneg _)).mp ?_
  rw [complexMetricNorm_ortho (flat_ortho D hp),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),formNorm_sq]
  simp only [Index,Fintype.sum_prod_type,Fintype.sum_unique]
  refine Finset.sum_congr rfl fun I _ => ?_
  congr 2
  rw [complexComponents,components_eq_evaluate,components_eq_evaluate,← covariant_apply,
    ← covariant_apply]
  apply Complex.ext <;> simp [complexForm]

end Mixed

end Curvature.Optical.PhaseSlab
