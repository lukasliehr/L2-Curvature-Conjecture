import Curvature.Connection.Equations.CurrentAlgebra
import Curvature.Connection.Equations.YangMills

/-!
# The curvature difference and the conserved current

Definition `st:x3-040:current` and Lemma `st:connection:current-lemma`.
The forms are defined on all tangent vectors, and their frame components are
the elements of the frame algebra with the same letters. Conservation is the
vanishing double divergence of the alternating entries of the difference.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection.Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t) {X Y : ∀ p : M, TangentSpace I p}

/-- The commutator two-form of the connection. -/
def Wform (p : M) : TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ] Mat :=
  LinearMap.mk₂ ℝ (fun X Y => comm (C.Aform p X) (C.Aform p Y))
    (fun X Y Z => by rw [map_add, comm, comm, comm, add_mul, mul_add]; abel)
    (fun c X Y => by rw [map_smul, comm, comm, smul_mul_assoc, mul_smul_comm, smul_sub])
    (fun X Y Z => by rw [map_add, comm, comm, comm, add_mul, mul_add]; abel)
    (fun c X Y => by rw [map_smul, comm, comm, smul_mul_assoc, mul_smul_comm, smul_sub])

theorem Wform_apply (p : M) (X Y : TangentSpace I p) :
    C.Wform p X Y = comm (C.Aform p X) (C.Aform p Y) := rfl

/-- The curvature without its commutator part. -/
def Hform (p : M) : TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ] Mat := C.Fform p - C.Wform p

theorem Hform_apply (p : M) (X Y : TangentSpace I p) :
    C.Hform p X Y = C.Fform p X Y - C.Wform p X Y := rfl

/-- Frame components of the current. -/
def current (ν : Fin 4) (p : M) : Mat :=
  -C.divTwoMatrix C.Wform ν p - ∑ μ, comm (C.raisedA μ p) (C.F μ ν p)

/-- The current as a matrix-valued one-form. -/
def Jform (p : M) : TangentSpace I p →ₗ[ℝ] Mat :=
  ∑ ν, (g p (C.e ν p)).toLinearMap.smulRight (sign ν • C.current ν p)

theorem Jform_apply (p : M) (X : TangentSpace I p) :
    C.Jform p X = ∑ ν, (sign ν * g p (C.e ν p) X) • C.current ν p := by
  rw [Jform, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun ν _ => by
    rw [LinearMap.smulRight_apply, smul_smul, mul_comm]; rfl

theorem Jform_frame (ν : Fin 4) (p : M) : C.Jform p (C.e ν p) = C.current ν p := by
  rw [C.Jform_apply, Finset.sum_eq_single ν]
  · rw [C.gram, if_pos rfl, sign_mul, one_smul]
  · intro μ _ hμ
    rw [C.gram, if_neg hμ, mul_zero, zero_smul]
  · exact fun h => absurd (Finset.mem_univ ν) h

theorem Wform_alt (p : M) (X : TangentSpace I p) : C.Wform p X X = 0 := sub_self _

theorem Hform_alt (p : M) (X : TangentSpace I p) : C.Hform p X X = 0 := by
  rw [C.Hform_apply, C.Fform_diag, C.Wform_alt, sub_zero]

theorem smooth_Wform (hX : SmoothField I X) (hY : SmoothField I Y) (u v : Fin 4) :
    SmoothScalar I fun q => C.Wform q (X q) (Y q) u v := by
  simp only [C.Wform_apply, comm, Matrix.sub_apply, Matrix.mul_apply]
  exact (SmoothScalar.sum _ fun l => (C.smooth_Aform hX u l).mul (C.smooth_Aform hY l v)).sub
    (SmoothScalar.sum _ fun l => (C.smooth_Aform hY u l).mul (C.smooth_Aform hX l v))

theorem smooth_Hform (hX : SmoothField I X) (hY : SmoothField I Y) (u v : Fin 4) :
    SmoothScalar I fun q => C.Hform q (X q) (Y q) u v :=
  (C.smooth_Fform hX hY u v).sub (C.smooth_Wform hX hY u v)

/-- Divergences of forms are values of divergences in the frame algebra. -/
theorem ev_dtwo {W : ∀ p : M, LinearMap.BilinForm ℝ (TangentSpace I p)}
    {w : Fin 4 → Fin 4 → smoothAlgebra I M}
    (hw : ∀ i j q, W q (C.e i q) (C.e j q) = (w i j).1 q) (ν : Fin 4) (p : M) :
    C.divTwo W ν p = ev I p (C.algebra.dtwo w ν) := by
  have hs (i j : Fin 4) : SmoothScalar I fun q => W q (C.e i q) (C.e j q) := by
    simp only [hw]
    exact (w i j).2
  rw [C.divTwo_eq W hs]
  simp only [C.derivative_frame, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, hw, FrameAlgebra.dtwo, map_sub, map_mul]
  rfl

theorem ev_ddiv {η : ∀ p : M, Dual ℝ (TangentSpace I p)} {w : Fin 4 → smoothAlgebra I M}
    (hw : ∀ i q, η q (C.e i q) = (w i).1 q) (p : M) :
    C.divOne η p = ev I p (C.algebra.ddiv w) := by
  have hs (i : Fin 4) : SmoothScalar I fun q => η q (C.e i q) := by
    simp only [hw]
    exact (w i).2
  rw [C.divOne_eq η hs]
  simp only [C.derivative_frame, map_sum, map_smul, smul_eq_mul, hw, FrameAlgebra.ddiv,
    FrameAlgebra.dOne, map_sub, map_mul]
  rfl

theorem evm_dtwo {W : ∀ p : M, TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ] Mat}
    {w : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) (smoothAlgebra I M)}
    (hw : ∀ i j q, W q (C.e i q) (C.e j q) = evm I q (w i j)) (ν : Fin 4) (p : M) :
    C.divTwoMatrix W ν p = evm I p (C.algebra.dtwoM w ν) := by
  ext u v
  rw [evm_apply, C.algebra.dtwoM_apply, ← ev_apply, ← C.ev_dtwo (W := slotTwo W u v)]
  · rfl
  · exact fun i j q => congrArg (fun U : Mat => U u v) (hw i j q)

theorem evm_ddiv {η : ∀ p : M, TangentSpace I p →ₗ[ℝ] Mat}
    {w : Fin 4 → Matrix (Fin 4) (Fin 4) (smoothAlgebra I M)}
    (hw : ∀ i q, η q (C.e i q) = evm I q (w i)) (p : M) :
    C.divMatrix η p = evm I p (C.algebra.ddivM w) := by
  ext u v
  rw [evm_apply, C.algebra.ddivM_apply, ← ev_apply, ← C.ev_ddiv (η := slot η u v)]
  · rfl
  · exact fun i q => congrArg (fun U : Mat => U u v) (hw i q)

theorem evm_W (μ ν : Fin 4) (p : M) :
    evm I p (C.algebra.W μ ν) = C.Wform p (C.e μ p) (C.e ν p) := evm_lie I p _ _

theorem evm_H (μ ν : Fin 4) (p : M) :
    evm I p (C.algebra.H μ ν) = C.Hform p (C.e μ p) (C.e ν p) := by
  rw [FrameAlgebra.H, map_sub, C.evm_F, C.evm_W]
  rfl

theorem evm_contraction (ν : Fin 4) (p : M) :
    evm I p (C.algebra.contraction ν) = ∑ μ, comm (C.raisedA μ p) (C.F μ ν p) := by
  rw [FrameAlgebra.contraction, map_sum]
  exact Finset.sum_congr rfl fun μ _ => by
    rw [map_smul, C.raised_comm, evm_comm, C.evm_A, C.evm_F]

theorem evm_J (ν : Fin 4) (p : M) : evm I p (C.algebra.J ν) = C.current ν p := by
  rw [FrameAlgebra.J, map_sub, map_neg, C.evm_contraction, current,
    C.evm_dtwo (w := C.algebra.W) fun i j q => (C.evm_W i j q).symm]

theorem smooth_current (ν u v : Fin 4) : SmoothScalar I fun q => C.current ν q u v := by
  have h : (fun q => C.current ν q u v) = (C.algebra.J ν u v).1 :=
    funext fun q => congrArg (fun U : Mat => U u v) (C.evm_J ν q).symm
  rw [h]
  exact (C.algebra.J ν u v).2

theorem smooth_Jform (hX : SmoothField I X) (u v : Fin 4) :
    SmoothScalar I fun q => C.Jform q (X q) u v := by
  simp only [C.Jform_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact SmoothScalar.sum _ fun ν => ((SmoothScalar.constant (sign ν)).mul
    (C.metric.smooth_pair (C.smooth ν) hX)).mul (C.smooth_current ν u v)

/-- The difference form and the commutator form are smooth and alternating. -/
theorem regular_WH :
    (External.SmoothArray I (finBasis ℝ E)
      (fun uv : Fin 4 × Fin 4 => External.two I (slotTwo C.Wform uv.1 uv.2)) ∧
        ∀ u v, External.Alternating I (slotTwo C.Wform u v)) ∧
    External.SmoothArray I (finBasis ℝ E)
      (fun uv : Fin 4 × Fin 4 => External.two I (slotTwo C.Hform uv.1 uv.2)) ∧
        ∀ u v, External.Alternating I (slotTwo C.Hform u v) :=
  ⟨⟨fun uv => External.regular_two C.metric.toSmoothMetric C.e sign C.smooth C.decompose _ _
      fun i j => C.smooth_Wform (C.smooth i) (C.smooth j) uv.1 uv.2,
    fun u v p X => congrArg (fun U : Mat => U u v) (C.Wform_alt p X)⟩,
    fun uv => External.regular_two C.metric.toSmoothMetric C.e sign C.smooth C.decompose _ _
      fun i j => C.smooth_Hform (C.smooth i) (C.smooth j) uv.1 uv.2,
    fun u v p X => congrArg (fun U : Mat => U u v) (C.Hform_alt p X)⟩

/-- The current is a smooth matrix-valued one-form. -/
theorem regular_J :
    External.SmoothArray I (finBasis ℝ E)
      (fun uv : Fin 4 × Fin 4 => External.one I (slot C.Jform uv.1 uv.2)) :=
  fun uv => External.regular_one C.metric.toSmoothMetric C.e sign C.smooth C.decompose _ _
    fun i => C.smooth_Jform (C.smooth i) uv.1 uv.2

/-- The difference form is the antisymmetrized external derivative of the connection. -/
theorem Hform_eq (hX : SmoothField I X) (hY : SmoothField I Y) (p : M) :
    C.Hform p (X p) (Y p) = C.covOne C.Aform X Y p - C.covOne C.Aform Y X p := by
  have ht : VectorField.mlieBracket I X Y p =
      C.metric.vectorDerivative Y p (X p) - C.metric.vectorDerivative X p (Y p) :=
    (Cartan.torsion C.metric.toSmoothMetric X Y p).symm
  rw [C.Hform_apply, C.cartan hX hY, C.Wform_apply, covOne, covOne, ht, map_sub]
  abel

/-- A Ricci flat setting has a vacuum frame algebra. -/
theorem algebra_vacuum (hv : C.metric.Vacuum) : C.algebra.Vacuum where
  ricci μ ν := ev_ext fun p => by
    have h := C.ricci_trace_F p μ ν
    rw [SmoothMetric.ricciValue, hv] at h
    rw [map_sum, map_zero]
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) h.symm
    exact congrArg (fun U : Mat => U l ν) (C.evm_F l μ)
  yang ν := by
    refine Matrix.ext fun u v => ev_ext fun p => ?_
    have h := C.yang_mills hv ν p
    rw [C.evm_dtwo (w := C.algebra.F) fun i j q => (C.evm_F i j).symm, ← C.evm_contraction,
      ← map_add] at h
    exact congrArg (fun U : Mat => U u v) h

/-- In vacuum the difference form has divergence equal to the current. -/
theorem divergence_H (hv : C.metric.Vacuum) (ν : Fin 4) (p : M) :
    C.divTwoMatrix C.Hform ν p = C.Jform p (C.e ν p) := by
  rw [C.evm_dtwo (w := C.algebra.H) fun i j q => (C.evm_H i j q).symm,
    (C.algebra_vacuum hv).divergence, C.evm_J, C.Jform_frame]

/-- Conservation of the current on the whole spacetime. -/
theorem conservation (hv : C.metric.Vacuum) (p : M) : C.divMatrix C.Jform p = 0 := by
  rw [C.evm_ddiv (w := C.algebra.J) fun i q => (C.Jform_frame i q).trans (C.evm_J i q).symm,
    (C.algebra_vacuum hv).conservation, map_zero]

/-- The normal derivative of the temporal component of the current. -/
theorem T_current (hv : C.metric.Vacuum) (p : M) :
    matrix C.T (fun q => C.Jform q (C.e 0 q)) p =
      C.spatialDivMatrix C.Jform p + ∑ i : Fin 3, C.a i p • C.Jform p (C.e i.succ p) := by
  have h := C.divergence C.Jform (fun i u v => C.smooth_Jform (C.smooth i) u v) p
  rw [C.conservation hv, add_assoc] at h
  rw [neg_add_eq_zero.mp h.symm]
  exact add_comm _ _

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Level I J t s j)

/-- The same equation with the intrinsic divergence of the leaf restriction. -/
theorem T_current_leaf (hv : C.metric.Vacuum) (p : N) :
    matrix C.T (fun q => C.Jform q (C.e 0 q)) (j p) =
      Matrix.of (fun u v => C.restrictDiv L (slot C.Jform u v) p) +
        ∑ i : Fin 3, C.a i (j p) • C.Jform (j p) (C.e i.succ (j p)) := by
  rw [C.T_current hv]
  congr 1
  ext u v
  exact C.spatialDiv_leaf L (slot C.Jform u v) (fun i => C.smooth_Jform (C.smooth i) u v) p

end Curvature.Connection.Setting
