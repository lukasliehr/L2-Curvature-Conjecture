import Curvature.Dispersive.Phase.Gram
import Curvature.Dispersive.Phase.Null
import Curvature.Measure.Coarea.NullSetting.Smooth

/-!
# The Gram matrix of the optical map

Lemma `st:dispersive:chart`. In an orthonormal angular basis the coordinates of the
optical map on a slice are u and its two angular derivatives. By the null identities
their slice gradients are b⁻¹N and −b⁻²dᵢN + b⁻¹∂ᵢN, whose pairings form the matrix
AA* of the differential A of the optical map. `GramMatrix.near_one` gives the bound.
-/

open Set Module Manifold
open scoped Manifold Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Dispersive

open Angular (Sphere Space planeAt)
open Coarea (sliceGradient)

local notation "R³" => EuclideanSpace ℝ (Fin 3)

section Target

variable {θ : Sphere} (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ))

/-- The orthonormal basis of the target consisting of the unit of ℝ and an angular basis. -/
def targetBasis : OrthonormalBasis (Fin 3) ℝ (Target θ) :=
  ((OrthonormalBasis.singleton (Fin 1) ℝ).prod e).reindex finSumFinEquiv

theorem target_zero (y : Target θ) : (targetBasis e).repr y 0 = y.fst := by
  rw [OrthonormalBasis.repr_apply_apply,targetBasis,OrthonormalBasis.reindex_apply]
  change ⟪((OrthonormalBasis.singleton (Fin 1) ℝ).prod e) (Sum.inl 0),y⟫ = _
  rw [OrthonormalBasis.prod_apply]
  simp

theorem target_succ (y : Target θ) (i : Fin 2) :
    (targetBasis e).repr y i.succ = e.repr y.snd i := by
  have hi : (finSumFinEquiv (m := 1) (n := 2)).symm i.succ = Sum.inr i := by
    fin_cases i <;> rfl
  have hr : targetBasis e i.succ = ((OrthonormalBasis.singleton (Fin 1) ℝ).prod e) (Sum.inr i) :=
    (OrthonormalBasis.reindex_apply _ _ _).trans
      (congrArg ((OrthonormalBasis.singleton (Fin 1) ℝ).prod e) hi)
  rw [OrthonormalBasis.repr_apply_apply,hr,OrthonormalBasis.prod_apply,
    OrthonormalBasis.repr_apply_apply]
  simp

end Target

namespace PhaseFamily

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} {o : DivCurl.TimeOrientation I g} {u : M × Sphere → ℝ}
    (h : PhaseFamily (V := V) I g J t P j o u)

local notation "S" => 𝓘(ℝ,V)

/-- The three coordinates (u,∂₁u,∂₂u) of the optical map as functions on the slab. -/
def coordinate (θ : Sphere) (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) : Fin 3 → M → ℝ :=
  Fin.cons (fun p => u (p,θ)) fun i => h.label θ (e i)

theorem coordinate_eq (r : J) (θ : Sphere) (z : P r)
    (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) (i : Fin 3) :
    (targetBasis e).repr (h.Φ r θ z) i = h.coordinate θ e i (j r z) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (target_zero e _).trans (h.Φ_coordinates r θ z e 0).1
  · exact (target_succ e _ i).trans (h.Φ_coordinates r θ z e i).2

theorem smooth_coordinate (θ : Sphere) (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ))
    (i : Fin 3) : SmoothScalar I (h.coordinate θ e i) :=
  Fin.cases (h.smooth_at θ) (fun i => h.smooth_label θ (e i)) i

/-- The metric at a point as an algebraic bilinear form. -/
def form (_ : PhaseFamily (V := V) I g J t P j o u) (p : M) :
    LinearMap.BilinForm ℝ (TangentSpace I p) :=
  LinearMap.mk₂ ℝ (fun v w => g p v w) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)

/-- The matrix g(∇φᵢ,∇φₖ) of the optical coordinates. -/
def gramMatrix (p : M) (θ : Sphere) (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  GramMatrix.gram (h.form p) fun i => sliceGradient I g t (h.coordinate θ e i) p

theorem gramMatrix_eq (p : M) (θ : Sphere) (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) :
    h.gramMatrix p θ e = GramMatrix.gram (h.form p)
      (GramMatrix.rows (h.b p θ) (fun i => h.db p θ (e i)) (h.N p θ)
        fun i => h.dN p θ (e i)) := by
  refine congrArg _ (funext fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · exact h.grad_eq p θ
  · exact h.grad_label p (e i)

/-- The differential of the optical map on a slice in orthonormal coordinates. -/
def opticalD (r : J) (θ : Sphere) (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) (z : P r) :
    TangentSpace S z →L[ℝ] R³ :=
  mfderiv S 𝓘(ℝ,R³) (fun y => (targetBasis e).repr (h.Φ r θ y)) z

variable [FiniteDimensional ℝ V] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)]

omit [FiniteDimensional ℝ V] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] in
theorem smooth_restrict (r : J) (θ : Sphere) (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ))
    (i : Fin 3) : ContMDiff S 𝓘(ℝ,ℝ) ∞ (h.coordinate θ e i ∘ j r) :=
  (Coarea.scalar_contMDiff (h.smooth_coordinate θ e i)).comp (h.smooth r)

omit [FiniteDimensional ℝ V] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] in
/-- The optical map is smooth on each slice. -/
theorem smooth_coordinates (r : J) (θ : Sphere)
    (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) :
    ContMDiff S 𝓘(ℝ,R³) ∞ (fun y => (targetBasis e).repr (h.Φ r θ y)) := by
  have he : (fun y => (targetBasis e).repr (h.Φ r θ y)) =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ fun y i => h.coordinate θ e i (j r y) := by
    funext y
    ext i
    exact h.coordinate_eq r θ y e i
  rw [he]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contMDiff.comp
    (contMDiff_pi_space.mpr fun i => h.smooth_restrict r θ e i)

omit [FiniteDimensional ℝ V] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] in
theorem opticalD_apply (r : J) (θ : Sphere) (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ))
    (z : P r) (X : TangentSpace S z) (i : Fin 3) :
    h.opticalD r θ e z X i = mvfderiv S (h.coordinate θ e i ∘ j r) z X := by
  have hc := ((h.smooth_coordinates r θ e).mdifferentiable (by simp) z)
  have hp : HasMFDerivAt 𝓘(ℝ,R³) 𝓘(ℝ,ℝ) (fun y : R³ => y i) ((targetBasis e).repr (h.Φ r θ z))
      (EuclideanSpace.proj i : R³ →L[ℝ] ℝ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i : R³ →L[ℝ] ℝ).hasMFDerivAt
  have hf := (hp.comp z hc.hasMFDerivAt).mfderiv
  have he : (fun y : R³ => y i) ∘ (fun y => (targetBasis e).repr (h.Φ r θ y)) =
      h.coordinate θ e i ∘ j r := funext fun y => h.coordinate_eq r θ y e i
  rw [he] at hf
  exact (DFunLike.congr_fun hf X).symm

/-- The intrinsic gradient of an optical coordinate on the slice. -/
def rowGradient (r : J) (θ : Sphere) (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) (z : P r)
    (i : Fin 3) : TangentSpace S z :=
  gradient S (inducedField S I (j r) g) (h.coordinate θ e i ∘ j r) z

theorem gramMatrix_intrinsic (r : J) (θ : Sphere)
    (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) (z : P r) (i k : Fin 3) :
    h.gramMatrix (j r z) θ e i k =
      inducedField S I (j r) g z (h.rowGradient r θ e z i) (h.rowGradient r θ e z k) := by
  have hd (i : Fin 3) := slice_gradient h.toTemporalSlab (r := r) (x := z)
    ((h.smooth_coordinate θ e i).mdifferentiable (j r z))
  rw [inducedField_apply]
  exact (congrArg₂ (fun v w => g (j r z) v w) (hd i) (hd k)).symm

/-- The adjoint of the differential, y ↦ Σ yᵢ∇φᵢ. -/
def adjoint (r : J) (θ : Sphere) (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) (z : P r) :
    R³ →ₗ[ℝ] TangentSpace S z :=
  ∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i : R³ →L[ℝ] ℝ).toLinearMap.smulRight
    (h.rowGradient r θ e z i)

omit [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] in
theorem adjoint_apply (r : J) (θ : Sphere) (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ))
    (z : P r) (y : R³) : h.adjoint r θ e z y = ∑ i, y i • h.rowGradient r θ e z i := by
  simp [adjoint]

theorem adjoint_pair (r : J) (θ : Sphere) (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ))
    (z : P r) (y : R³) (X : TangentSpace S z) :
    inducedField S I (j r) g z (h.adjoint r θ e z y) X = ⟪y,h.opticalD r θ e z X⟫ := by
  rw [adjoint_apply,map_sum,sum_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_apply,opticalD_apply,rowGradient,
    (h.slice_metric r).toSmoothMetric.gradient_pairing,smul_eq_mul]
  exact mul_comm _ _

theorem opticalD_adjoint (r : J) (θ : Sphere)
    (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) (z : P r) (y : R³) :
    h.opticalD r θ e z (h.adjoint r θ e z y) =
      euclideanOperator (h.gramMatrix (j r z) θ e) y := by
  ext i
  rw [opticalD_apply,← (h.slice_metric r).toSmoothMetric.gradient_pairing,adjoint_apply,map_sum,
    euclideanOperator_apply]
  change _ = ∑ k, h.gramMatrix (j r z) θ e i k * y k
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul,h.gramMatrix_intrinsic,smul_eq_mul,mul_comm]
  rfl

/-- Lemma `st:dispersive:chart`. The matrix 𝒢 of the slice gradients of the optical
coordinates is AA* for A = dΦ. It has the stated block form and is within 10ε of the
identity in operator norm. -/
theorem optical_gram (r : J) (z : P r) (θ : Sphere)
    (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) {ε : ℝ} (h0 : 0 ≤ ε) (hε : ε ≤ 1/20)
    (h₂ : h.D2At ε (j r z) θ) (h₃ : h.D3At ε (j r z) θ) :
    let p := j r z
    let 𝒢 := h.gramMatrix p θ e
    (∀ i X, h.opticalD r θ e z X i =
      inducedField S I (j r) g z (h.rowGradient r θ e z i) X) ∧
    (∀ i k, 𝒢 i k =
      inducedField S I (j r) g z (h.rowGradient r θ e z i) (h.rowGradient r θ e z k)) ∧
    (∀ y X, inducedField S I (j r) g z (h.adjoint r θ e z y) X =
      ⟪y,h.opticalD r θ e z X⟫) ∧
    (∀ y, h.opticalD r θ e z (h.adjoint r θ e z y) = euclideanOperator 𝒢 y) ∧
    𝒢 0 0 = (h.b p θ)⁻¹^2 ∧
    (∀ i, 𝒢 0 i.succ = -((h.b p θ)⁻¹^3 * h.db p θ (e i))) ∧
    (∀ i, 𝒢 i.succ 0 = -((h.b p θ)⁻¹^3 * h.db p θ (e i))) ∧
    (∀ i k, 𝒢 i.succ k.succ = (h.b p θ)⁻¹^2 * h.Gram p θ (e i) (e k) +
      (h.b p θ)⁻¹^4 * (h.db p θ (e i) * h.db p θ (e k))) ∧
    ‖euclideanOperator (𝒢 - 1)‖ ≤ 10*ε ∧ 10*ε ≤ 1/2 := by
  intro p 𝒢
  have hs (x y : TangentSpace I p) : h.form p x y = h.form p y x := h.metric.symm p x y
  have hN : h.form p (h.N p θ) (h.N p θ) = 1 := h.N_unit p θ
  have hW i : h.form p (h.N p θ) (h.dN p θ (e i)) = 0 := h.N_dN p (e i)
  obtain ⟨g₀,g₁,g₂,g₃⟩ := GramMatrix.block (b := h.b p θ) (d := fun i => h.db p θ (e i))
    hs hN hW
  refine ⟨fun i X => ?_,h.gramMatrix_intrinsic r θ e z,h.adjoint_pair r θ e z,
    h.opticalD_adjoint r θ e z,?_⟩
  · rw [opticalD_apply,rowGradient,(h.slice_metric r).toSmoothMetric.gradient_pairing]
  dsimp only [𝒢]
  rw [h.gramMatrix_eq]
  refine ⟨g₀,g₁,g₂,g₃,GramMatrix.near_one hs hN hW h0 hε ?_ (fun i => ?_) (fun i k => ?_),
    by linarith⟩
  · exact (le_add_of_nonneg_right (norm_nonneg (h.db p θ))).trans h₂
  · refine ((h.db p θ).le_opNorm (e i)).trans ?_
    rw [e.orthonormal.1 i,mul_one]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans h₂
  · have hv := h₃ (e i) (e k)
    rw [e.orthonormal.1 i,e.orthonormal.1 k,mul_one,mul_one,
      orthonormal_iff_ite.mp e.orthonormal i k] at hv
    exact hv

end PhaseFamily

end Curvature.Dispersive
