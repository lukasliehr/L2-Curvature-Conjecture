import Curvature.Strichartz.Parametrix.Hypotheses
import Curvature.Connection.Entries.Rotation
import Curvature.LeafInverse.Rotation
import Curvature.Optical.Cylinder.Acceleration

/-!
# The Hessian of the phase in the optical frame

Lemma `st:strichartz-energy-bridge:hessian-frame`. The slice gradient `∇u = b⁻¹N` is differentiated
in the smooth spatial frame, which gives the leaf Hessian of the phase. The null derivatives follow
from the symmetry of the spacetime Hessian and the identity `grad u = σb⁻¹ℓ`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Matrix Topology
noncomputable section

namespace Curvature.Strichartz

open Angular (Sphere)
open Harmonic (X)

/-- An orthonormal change of a triple preserves the sum of the squares. -/
theorem sum_sq_rotation {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : O * Oᵀ = 1) (v : Fin 3 → ℝ) :
    ∑ a, (∑ i, O a i * v i) ^ 2 = ∑ i, v i ^ 2 := by
  have h₁ : (O *ᵥ v) ⬝ᵥ (O *ᵥ v) = v ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec,Matrix.vecMul_mulVec,mul_eq_one_comm.mp hO,
      Matrix.vecMul_one]
  simpa only [dotProduct,Matrix.mulVec,← pow_two] using h₁

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} (C : Connection.Setting I g t)

/-- The leaf Hessian as a bilinear form on spatial vectors. -/
def leafHessian (φ : M → ℝ) (p : M) (x y : TangentSpace I p) : ℝ :=
  ∑ i : Fin 3, ∑ k : Fin 3, g p x (C.e i.succ p) * g p y (C.e k.succ p) * hessianD C φ p (i,k)

/-- Spatial vectors are combinations of the spatial frame. -/
theorem spatial_expand {p : M} {x : TangentSpace I p} (hx : mvfderiv I t p x = 0) :
    x = ∑ i : Fin 3, g p x (C.e i.succ p) • C.e i.succ p := by
  have h₀ : g p x (C.e 0 p) = 0 := by
    rw [C.e_zero,normal,map_smul,smul_eq_mul,C.metric.symm,C.metric.toSmoothMetric.gradient_pairing,
      hx,mul_zero]
  conv_lhs => rw [C.decompose p x,Fin.sum_univ_succ]
  simp only [h₀,mul_zero,zero_smul,zero_add,Connection.sign_succ,one_mul]

/-- The bilinear form is the Hessian of the restriction for the induced metric of a leaf. -/
theorem leafHessian_level {K N : Type*} [TopologicalSpace K] [TopologicalSpace N]
    [ChartedSpace K N] {J : ModelWithCorners ℝ X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Connection.Level I J t s j) {φ : M → ℝ} (hφ : SmoothScalar I φ) (q : N)
    (x y : TangentSpace J q) : leafHessian C φ (j q) (mfderiv J I j q x) (mfderiv J I j q y) =
      Connection.hessian (C.spatial L).toSmoothMetric (φ ∘ j) q x y := by
  have he (z : TangentSpace J q) :
      z = ∑ i : Fin 3, g (j q) (mfderiv J I j q z) (C.e i.succ (j q)) • C.leafE J j i q := by
    apply L.injective q
    rw [map_sum]
    simp only [map_smul,C.push_leafE L]
    refine spatial_expand C ?_
    have := L.tangent C.metric.toSmoothMetric C.clock C.timelike C.dim q
    exact LinearMap.mem_ker.mp (this ▸ LinearMap.mem_range_self _ z)
  let B := Connection.hessian (C.spatial L).toSmoothMetric (φ ∘ j) q
  have h₁ : B x y = ∑ i : Fin 3, g (j q) (mfderiv J I j q x) (C.e i.succ (j q)) *
      B (C.leafE J j i q) y := by
    conv_lhs => rw [he x]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
  have h₂ (v : TangentSpace J q) : B v y = ∑ k : Fin 3,
      g (j q) (mfderiv J I j q y) (C.e k.succ (j q)) * B v (C.leafE J j k q) := by
    conv_lhs => rw [he y]
    simp only [map_sum,map_smul,smul_eq_mul]
  refine Eq.trans ?_ h₁.symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h₂,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hessianD_leaf C L hφ,mul_assoc]

namespace Phase

variable {σ : ℝ} {u : M × Sphere → ℝ} (U : Phase I g t σ u)

/-- The second form `θ(x,y) = g(∇_x N,y)` of the sections. -/
def theta (p : M) (θ : Sphere) (x y : TangentSpace I p) : ℝ :=
  g p (C.metric.vectorDerivative (fun q => U.N q θ) p x) y

/-- The null form `χ(x,y) = 𝐠(𝐃_x ℓ,y)`. -/
def chi (p : M) (θ : Sphere) (x y : TangentSpace I p) : ℝ :=
  g p (C.metric.vectorDerivative (fun q => U.ell q θ) p x) y

/-- The past generator reflected in the section, `ℓ̲ = T - σN`. -/
def ellBar (p : M) (θ : Sphere) : TangentSpace I p := normal I g t p - σ • U.N p θ

/-- The one-form `ζ(x) = ½ 𝐠(𝐃_{ℓ̲}ℓ,x)`. -/
def zeta (p : M) (θ : Sphere) (x : TangentSpace I p) : ℝ :=
  1/2 * g p (C.metric.vectorDerivative (fun q => U.ell q θ) p (U.ellBar p θ)) x

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : Time.Domain} {P : J → Type*}
    [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M}
    (h : Coarea.TemporalSlab (V := V) I g J t P j) (ht : SmoothScalar I t)
include h ht

/-- The null lapse, the normal and the generator are smooth at a fixed angle. -/
theorem smooth_fields (θ : Sphere) : SmoothScalar I (fun p => U.b p θ) ∧
    SmoothField I (fun p => U.N p θ) ∧ SmoothField I (fun p => U.ell p θ) := by
  have hf := U.fixed_fields h ht θ
  have h₁ : (U.fixed h ht θ).null.b = fun p => U.b p θ := funext fun p => (hf p).1
  have h₂ : (U.fixed h ht θ).null.N = fun p => σ • U.N p θ := funext fun p => (hf p).2.1
  have h₃ : (U.fixed h ht θ).null.L = fun p => U.ell p θ := funext fun p => (hf p).2.2
  have h₄ : SmoothField I (fun p => σ • U.N p θ) := h₂ ▸ (U.fixed h ht θ).null.smooth_N
  have h₅ : SmoothField I (fun p => σ • σ • U.N p θ) :=
    Coarea.smooth_smul_field (SmoothScalar.constant σ) h₄
  refine ⟨h₁ ▸ (U.fixed h ht θ).null.smooth_b,?_,h₃ ▸ (U.fixed h ht θ).null.smooth_L⟩
  simpa only [smul_smul,U.sign_sq,one_smul] using h₅

omit h in
/-- The entry formula for the leaf Hessian in the spatial frame. -/
theorem hessianD_entry (h : Coarea.TemporalSlab (V := V) I g J t P j) (p : M) (θ : Sphere)
    (i k : Fin 3) : hessianD C (fun q => u (q,θ)) p (i,k) =
      (U.b p θ)⁻¹ * U.theta C p θ (C.e i.succ p) (C.e k.succ p) -
        (U.b p θ)⁻¹ ^ 2 * mvfderiv I (fun q => U.b q θ) p (C.e i.succ p) *
          g p (U.N p θ) (C.e k.succ p) := by
  obtain ⟨hb,hN,_⟩ := U.smooth_fields h ht θ
  have hp := (U.b_pos p θ).ne'
  have hq : SmoothScalar I (fun q => frameD C u k.succ (q,θ)) :=
    (frameD_smooth C U.smooth k.succ).fixed θ
  have he : (fun q => U.b q θ * frameD C u k.succ (q,θ)) =
      fun q => g q (U.N q θ) (C.e k.succ q) := funext fun q => by
    rw [U.frame_space C h]
    exact mul_inv_cancel_left₀ (U.b_pos q θ).ne' _
  have hd := C.metric.toSmoothMetric.pair_deriv hN (C.smooth k.succ) p (C.e i.succ p)
  have h₁ : mvfderiv I (fun q => U.b q θ * frameD C u k.succ (q,θ)) p (C.e i.succ p) =
      U.b p θ * frameH C u i k (p,θ) +
        frameD C u k.succ (p,θ) * mvfderiv I (fun q => U.b q θ) p (C.e i.succ p) := by
    rw [mvfderiv_fun_mul (hb.mdifferentiable p) (hq.mdifferentiable p),add_apply,smul_apply,
      smul_apply,smul_eq_mul,smul_eq_mul]
    rfl
  have h₂ : g p (U.N p θ) (C.metric.vectorDerivative (C.e k.succ) p (C.e i.succ p)) =
      ∑ l : Fin 3, Gamma C i k l p * U.component C l p θ := by
    have hz : g p (U.N p θ) (C.e 0 p) = 0 := by
      rw [C.e_zero,C.metric.symm]
      exact (Dispersive.time_perp_iff h p _).mpr (U.N_tangent h p θ)
    rw [C.derivative_frame,map_sum,Fin.sum_univ_succ,map_smul,hz,smul_zero,zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul,smul_eq_mul]
    rfl
  have h₃ : hessianD C (fun q => u (q,θ)) p (i,k) = frameH C u i k (p,θ) -
      ∑ l, Gamma C i k l p * frameD C u l.succ (p,θ) := rfl
  have h₄ : ∑ l, Gamma C i k l p * frameD C u l.succ (p,θ) =
      (U.b p θ)⁻¹ * ∑ l : Fin 3, Gamma C i k l p * U.component C l p θ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [U.frame_space C h]
    ring
  have h₅ : mvfderiv I (fun q => g q (U.N q θ) (C.e k.succ q)) p (C.e i.succ p) =
      U.theta C p θ (C.e i.succ p) (C.e k.succ p) +
        ∑ l : Fin 3, Gamma C i k l p * U.component C l p θ := hd.trans (congrArg _ h₂)
  have h₆ : U.b p θ * frameH C u i k (p,θ) +
      ((U.b p θ)⁻¹ * g p (U.N p θ) (C.e k.succ p)) *
        mvfderiv I (fun q => U.b q θ) p (C.e i.succ p) =
      U.theta C p θ (C.e i.succ p) (C.e k.succ p) +
        ∑ l : Fin 3, Gamma C i k l p * U.component C l p θ := by
    rw [← h₅,← he,h₁,U.frame_space C h]
    rfl
  rw [h₃,h₄]
  field_simp
  field_simp at h₆
  linear_combination h₆

end Phase

/-- A bilinear form on spatial vectors is determined by its entries in the spatial frame. -/
theorem bilinear_expand {p : M} (B : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    {x y : TangentSpace I p} (hx : mvfderiv I t p x = 0) (hy : mvfderiv I t p y = 0) :
    B x y = ∑ i : Fin 3, ∑ k : Fin 3, g p x (C.e i.succ p) * g p y (C.e k.succ p) *
      B (C.e i.succ p) (C.e k.succ p) := by
  have h₁ : B x y = ∑ i : Fin 3, g p x (C.e i.succ p) * B (C.e i.succ p) y := by
    conv_lhs => rw [spatial_expand C hx]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
  have h₂ (v : TangentSpace I p) :
      B v y = ∑ k : Fin 3, g p y (C.e k.succ p) * B v (C.e k.succ p) := by
    conv_lhs => rw [spatial_expand C hy]
    simp only [map_sum,map_smul,smul_eq_mul]
  rw [h₁]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h₂,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

/-- The covariant derivative of a sum of smooth fields. -/
theorem derivative_add {Y Z : ∀ p : M, TangentSpace I p} (hY : SmoothField I Y)
    (hZ : SmoothField I Z) (p : M) (v : TangentSpace I p) :
    C.metric.vectorDerivative (Y + Z) p v =
      C.metric.vectorDerivative Y p v + C.metric.vectorDerivative Z p v := by
  have he (μ : Fin 4) : g p (C.metric.vectorDerivative (Y + Z) p v) (C.e μ p) =
      g p (C.metric.vectorDerivative Y p v + C.metric.vectorDerivative Z p v) (C.e μ p) := by
    have h₁ := C.metric.toSmoothMetric.pair_deriv hY (C.smooth μ) p v
    have h₂ := C.metric.toSmoothMetric.pair_deriv hZ (C.smooth μ) p v
    have h₃ := C.metric.toSmoothMetric.pair_deriv (Coarea.smooth_add_field hY hZ) (C.smooth μ) p v
    have hs : (fun q => g q ((Y + Z) q) (C.frame q μ)) =
        fun q => g q (Y q) (C.frame q μ) + g q (Z q) (C.frame q μ) := funext fun q => by
      rw [Pi.add_apply,map_add,add_apply]
    have hy := (C.metric.smooth_pair hY (C.smooth μ)).mdifferentiable p
    have hz := (C.metric.smooth_pair hZ (C.smooth μ)).mdifferentiable p
    rw [hs,mvfderiv_fun_add hy hz,add_apply,h₁,h₂,Pi.add_apply,map_add,add_apply] at h₃
    rw [map_add,add_apply]
    change g p (C.metric.vectorDerivative (Y + Z) p v) (C.frame p μ) =
      g p (C.metric.vectorDerivative Y p v) (C.frame p μ) +
        g p (C.metric.vectorDerivative Z p v) (C.frame p μ)
    linear_combination -h₃
  rw [C.decompose p (C.metric.vectorDerivative (Y + Z) p v),
    C.decompose p (C.metric.vectorDerivative Y p v + C.metric.vectorDerivative Z p v)]
  exact Finset.sum_congr rfl fun μ _ => by rw [he]

namespace Phase

variable {σ : ℝ} {u : M × Sphere → ℝ} (U : Phase I g t σ u)

include U in
/-- The leaf Hessian of the phase is symmetric. -/
theorem hessian_symm (p : M) (θ : Sphere) (x y : TangentSpace I p) :
    leafHessian C (fun q => u (q,θ)) p x y = leafHessian C (fun q => u (q,θ)) p y x := by
  have hf : SmoothScalar I (fun q => u (q,θ)) := U.smooth.fixed θ
  have he (i k : Fin 3) : hessianD C (fun q => u (q,θ)) p (i,k) =
      hessianD C (fun q => u (q,θ)) p (k,i) := C.spatialHessian_symm hf i k p
  rw [leafHessian,leafHessian,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [he k i]
  ring

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : Time.Domain} {P : J → Type*}
    [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M}
    (h : Coarea.TemporalSlab (V := V) I g J t P j) (ht : SmoothScalar I t)
include U h ht

/-- `∇²u(x,y) = b⁻¹ θ(x,y) - b⁻² x(b) g(N,y)` for all spatial vectors. -/
theorem hessian_formula {p : M} {θ : Sphere} {x y : TangentSpace I p}
    (hx : mvfderiv I t p x = 0) (hy : mvfderiv I t p y = 0) :
    leafHessian C (fun q => u (q,θ)) p x y = (U.b p θ)⁻¹ * U.theta C p θ x y -
      (U.b p θ)⁻¹ ^ 2 * mvfderiv I (fun q => U.b q θ) p x * g p (U.N p θ) y := by
  let B : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
    (U.b p θ)⁻¹ • (g p).comp (C.metric.vectorDerivative (fun q => U.N q θ) p) -
      (mvfderiv I (fun q => U.b q θ) p).smulRight ((U.b p θ)⁻¹ ^ 2 • g p (U.N p θ))
  have hB (v w : TangentSpace I p) : B v w = (U.b p θ)⁻¹ * U.theta C p θ v w -
      (U.b p θ)⁻¹ ^ 2 * mvfderiv I (fun q => U.b q θ) p v * g p (U.N p θ) w := by
    change (U.b p θ)⁻¹ * U.theta C p θ v w -
      mvfderiv I (fun q => U.b q θ) p v * ((U.b p θ)⁻¹ ^ 2 * g p (U.N p θ) w) = _
    ring
  rw [← hB,bilinear_expand C B hx hy,leafHessian]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hB,U.hessianD_entry C ht h]

/-- `θ(x,N) = 0`. -/
theorem theta_normal (p : M) (θ : Sphere) (x : TangentSpace I p) :
    U.theta C p θ x (U.N p θ) = 0 := by
  obtain ⟨_,hN,_⟩ := U.smooth_fields h ht θ
  have hd := C.metric.toSmoothMetric.pair_deriv hN hN p x
  have hc : (fun q => g q (U.N q θ) (U.N q θ)) = fun _ => (1:ℝ) := funext fun q => U.N_unit q θ
  rw [hc,mvfderiv_const,zero_apply,C.metric.symm p (U.N p θ)] at hd
  change g p (C.metric.vectorDerivative (fun q => U.N q θ) p x) (U.N p θ) = 0
  linarith

/-- The three groups of entries of the Hessian in a frame of the section and its normal. -/
theorem hessian_blocks {p : M} {θ : Sphere} {x y : TangentSpace I p}
    (hx : mvfderiv I t p x = 0) (hy : mvfderiv I t p y = 0)
    (hu : mvfderiv I (fun q => u (q,θ)) p y = 0) :
    leafHessian C (fun q => u (q,θ)) p x y = (U.b p θ)⁻¹ * U.theta C p θ x y ∧
      leafHessian C (fun q => u (q,θ)) p x (U.N p θ) =
        -(U.b p θ)⁻¹ ^ 2 * mvfderiv I (fun q => U.b q θ) p x ∧
      leafHessian C (fun q => u (q,θ)) p (U.N p θ) x =
        -(U.b p θ)⁻¹ ^ 2 * mvfderiv I (fun q => U.b q θ) p x ∧
      leafHessian C (fun q => u (q,θ)) p (U.N p θ) (U.N p θ) =
        -(U.b p θ)⁻¹ ^ 2 * mvfderiv I (fun q => U.b q θ) p (U.N p θ) := by
  have hN := U.N_tangent h p θ
  have hz : g p (U.N p θ) y = 0 := by
    have := U.deriv_spatial h (θ := θ) hy
    rw [hu] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (inv_ne_zero (U.b_pos p θ).ne')
  have h₁ {v : TangentSpace I p} (hv : mvfderiv I t p v = 0) :
      leafHessian C (fun q => u (q,θ)) p v (U.N p θ) =
        -(U.b p θ)⁻¹ ^ 2 * mvfderiv I (fun q => U.b q θ) p v := by
    rw [U.hessian_formula C h ht hv hN,U.theta_normal C h ht,U.N_unit]
    ring
  refine ⟨?_,h₁ hx,(U.hessian_symm C p θ _ _).trans (h₁ hx),h₁ hN⟩
  rw [U.hessian_formula C h ht hx hy,hz,mul_zero,sub_zero]

/-- (iv) The second form is the difference of the null form and the leaf second form. -/
theorem theta_eq (p : M) (θ : Sphere) (x y : TangentSpace I p) :
    U.chi C p θ x y = -C.second p x y + σ * U.theta C p θ x y ∧
      U.theta C p θ x y = σ * (U.chi C p θ x y + C.second p x y) := by
  obtain ⟨_,hN,_⟩ := U.smooth_fields h ht θ
  have hT : SmoothField I (normal I g t) := C.e_zero ▸ C.smooth 0
  have hs : SmoothField I fun q => σ • U.N q θ :=
    Coarea.smooth_smul_field (SmoothScalar.constant σ) hN
  have hσ : C.metric.vectorDerivative (fun q => σ • U.N q θ) p x =
      σ • C.metric.vectorDerivative (fun q => U.N q θ) p x := by
    have := Optical.Cylinder.derivative_smul C.metric.toSmoothMetric C.atlas
      (SmoothScalar.constant σ) hN p x
    rwa [mvfderiv_const,zero_apply,zero_smul,zero_add] at this
  have hℓ : C.metric.vectorDerivative (fun q => U.ell q θ) p x =
      C.metric.vectorDerivative (normal I g t) p x +
        σ • C.metric.vectorDerivative (fun q => U.N q θ) p x :=
    (derivative_add C hT hs p x).trans (congrArg _ hσ)
  have hc : U.chi C p θ x y = -C.second p x y + σ * U.theta C p θ x y := by
    change g p (C.metric.vectorDerivative (fun q => U.ell q θ) p x) y = _
    rw [hℓ,map_add,add_apply,map_smul,smul_apply,smul_eq_mul]
    change _ = - -(g p (C.metric.vectorDerivative (normal I g t) p x) y) + _
    rw [neg_neg]
    rfl
  refine ⟨hc,?_⟩
  rw [hc]
  linear_combination -U.theta C p θ x y * U.sign_sq

omit ht in
/-- The spacetime Hessian of the phase annihilates the generator. -/
theorem hessian_ell (p : M) (θ : Sphere) (v : TangentSpace I p) :
    Connection.hessian C.metric.toSmoothMetric (fun q => u (q,θ)) p (U.ell p θ) v = 0 := by
  have hf : SmoothScalar I (fun q => u (q,θ)) := U.smooth.fixed θ
  have hW := Coarea.smooth_gradient C.metric.toSmoothMetric hf
  have hd := C.metric.toSmoothMetric.pair_deriv hW hW p v
  have hc : (fun q => g q (gradient I g (fun q => u (q,θ)) q) (gradient I g (fun q => u (q,θ)) q)) =
      fun _ => (0:ℝ) := funext fun q => U.null q θ
  rw [hc,mvfderiv_const,zero_apply,C.metric.symm p (gradient I g (fun q => u (q,θ)) p)] at hd
  have hz : g p (C.metric.vectorDerivative (gradient I g (fun q => u (q,θ))) p v)
      (gradient I g (fun q => u (q,θ)) p) = 0 := by linarith
  rw [Connection.hessian_symm _ hf]
  change g p (C.metric.vectorDerivative (gradient I g (fun q => u (q,θ))) p v) (U.ell p θ) = 0
  rw [U.gradient_eq h,map_smul,smul_eq_mul] at hz
  have hσ : σ ≠ 0 := by rcases U.sign with h | h <;> rw [h] <;> norm_num
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hσ (inv_ne_zero (U.b_pos p θ).ne'))

omit h ht U C [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem solve_lapse {b L Y s : ℝ} (hb : b ≠ 0) (hs : s * s = 1)
    (hd : b * (s * b⁻¹ * Y) + -s * b⁻¹ * L = 0) : L = b * Y := by
  have h₁ : s * b * (b * (s * b⁻¹ * Y) + -s * b⁻¹ * L) = (s * s) * (b * b⁻¹) * (b * Y - L) := by
    ring
  rw [hd,mul_zero,hs,mul_inv_cancel₀ hb,one_mul,one_mul] at h₁
  linarith

/-- (iv) The derivatives of the null lapse along the normal and the generator. -/
theorem lapse_derivatives (p : M) (θ : Sphere) :
    mvfderiv I (fun q => U.b q θ) p (U.N p θ) =
      σ / 2 * (mvfderiv I (fun q => U.b q θ) p (U.ell p θ) -
        mvfderiv I (fun q => U.b q θ) p (U.ellBar p θ)) ∧
    mvfderiv I (fun q => U.b q θ) p (U.ell p θ) =
      -U.b p θ * (C.second p (U.N p θ) (U.N p θ) -
        σ * (lapse I g t p)⁻¹ * mvfderiv I (lapse I g t) p (U.N p θ)) := by
  obtain ⟨hb,hN,_⟩ := U.smooth_fields h ht θ
  have hf : SmoothScalar I (fun q => u (q,θ)) := U.smooth.fixed θ
  have hT : SmoothField I (normal I g t) := C.e_zero ▸ C.smooth 0
  constructor
  · simp only [ell,ellBar,map_add,map_sub,map_smul,smul_eq_mul]
    linear_combination -mvfderiv I (fun q => U.b q θ) p (U.N p θ) * U.sign_sq
  · have hp := (U.b_pos p θ).ne'
    have hD := hf.directional hT
    have he : (fun q => U.b q θ * mvfderiv I (fun z => u (z,θ)) q (normal I g t q)) =
        fun _ => -σ := funext fun q => by
      rw [U.deriv_time h]
      have := (U.b_pos q θ).ne'
      field_simp
    have hd : mvfderiv I (fun q => U.b q θ * mvfderiv I (fun z => u (z,θ)) q (normal I g t q)) p
        (U.ell p θ) = 0 := by rw [he,mvfderiv_const,zero_apply]
    rw [mvfderiv_fun_mul (hb.mdifferentiable p) (hD.mdifferentiable p),add_apply,smul_apply,
      smul_apply,smul_eq_mul,smul_eq_mul,U.deriv_time h] at hd
    have hh := Connection.hessian_apply C.metric.toSmoothMetric hf hT p (U.ell p θ)
    rw [U.hessian_ell C h,← C.metric.toSmoothMetric.gradient_pairing (fun q => u (q,θ)),
      U.gradient_eq h,map_smul (g p),smul_apply,smul_eq_mul] at hh
    have hacc : g p (C.acceleration p) (U.N p θ) =
        (lapse I g t p)⁻¹ * mvfderiv I (lapse I g t) p (U.N p θ) := by
      have hx := spatial_expand C (U.N_tangent h p θ)
      have hl (i : Fin 3) : C.a i p =
          (lapse I g t p)⁻¹ * mvfderiv I (lapse I g t) p (C.e i.succ p) := by
        rw [C.acceleration_log]
        exact C.lapse_smooth.log_deriv p (lapse_pos (C.timelike p)) _
      conv_lhs => rw [hx]
      conv_rhs => rw [hx]
      simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : g p (C.acceleration p) (C.e i.succ p) = C.a i p := rfl
      rw [this,hl]
      ring
    have hz : g p (C.metric.vectorDerivative (normal I g t) p (U.ell p θ)) (normal I g t p) = 0 :=
      C.derivative_normal p _
    have hs : g p (U.ell p θ) (C.metric.vectorDerivative (normal I g t) p (U.ell p θ)) =
        σ * g p (C.acceleration p) (U.N p θ) - C.second p (U.N p θ) (U.N p θ) := by
      rw [C.metric.symm]
      conv_lhs => arg 2; rw [ell]
      rw [map_add,hz,zero_add,map_smul,smul_eq_mul]
      rw [show C.metric.vectorDerivative (normal I g t) p (U.ell p θ) = C.acceleration p +
        σ • C.metric.vectorDerivative (normal I g t) p (U.N p θ) by
          rw [ell,map_add,map_smul]; rfl]
      rw [map_add,add_apply,map_smul,smul_apply,smul_eq_mul]
      change _ = _ - -(g p (C.metric.vectorDerivative (normal I g t) p (U.N p θ)) (U.N p θ))
      linear_combination g p (C.metric.vectorDerivative (normal I g t) p (U.N p θ)) (U.N p θ) *
        U.sign_sq
    rw [hs,hacc] at hh
    have hq : mvfderiv I (fun z => mvfderiv I (fun q => u (q,θ)) z (normal I g t z)) p (U.ell p θ) =
        σ * (U.b p θ)⁻¹ * (σ * ((lapse I g t p)⁻¹ * mvfderiv I (lapse I g t) p (U.N p θ)) -
          C.second p (U.N p θ) (U.N p θ)) := (sub_eq_zero.mp hh.symm)
    rw [hq] at hd
    rw [solve_lapse hp U.sign_sq hd]
    ring

/-- (v) The two screen one-forms: `½𝐠(𝐃_x ℓ,ℓ̲) = k(x,σN)` for every `x`, and
`ζ(x) = k(x,σN) + x(log b)` for `x` tangent to the section. -/
theorem screen_forms (p : M) (θ : Sphere) (x : TangentSpace I p) :
    1/2 * U.chi C p θ x (U.ellBar p θ) = C.second p x (σ • U.N p θ) ∧
      (mvfderiv I t p x = 0 → mvfderiv I (fun q => u (q,θ)) p x = 0 →
        U.zeta C p θ x = C.second p x (σ • U.N p θ) +
          mvfderiv I (fun q => Real.log (U.b q θ)) p x) := by
  obtain ⟨hb,hN,hL⟩ := U.smooth_fields h ht θ
  have hf : SmoothScalar I (fun q => u (q,θ)) := U.smooth.fixed θ
  have hT : SmoothField I (normal I g t) := C.e_zero ▸ C.smooth 0
  have hNT : g p (U.N p θ) (normal I g t p) = 0 := by
    rw [C.metric.symm]
    exact (Dispersive.time_perp_iff h p _).mpr (U.N_tangent h p θ)
  have h₁ : 1/2 * U.chi C p θ x (U.ellBar p θ) = C.second p x (σ • U.N p θ) := by
    have hd := C.metric.toSmoothMetric.pair_deriv hN hT p x
    have hc : (fun q => g q (U.N q θ) (normal I g t q)) = fun _ => (0:ℝ) := funext fun q => by
      rw [C.metric.symm]
      exact (Dispersive.time_perp_iff h q _).mpr (U.N_tangent h q θ)
    rw [hc,mvfderiv_const,zero_apply] at hd
    have hz : C.second p x (normal I g t p) = 0 := C.second_normal_right p x
    have hn := U.theta_normal C h ht p θ x
    have hm : U.theta C p θ x (normal I g t p) = C.second p x (U.N p θ) := by
      change g p (C.metric.vectorDerivative (fun q => U.N q θ) p x) (normal I g t p) =
        -g p (C.metric.vectorDerivative (normal I g t) p x) (U.N p θ)
      have hs := C.metric.symm p (U.N p θ) (C.metric.vectorDerivative (normal I g t) p x)
      linear_combination -hd - hs
    have hlin (v : TangentSpace I p) : U.theta C p θ x (normal I g t p - v) =
        U.theta C p θ x (normal I g t p) - U.theta C p θ x v := map_sub _ _ _
    have hsm (c : ℝ) (v : TangentSpace I p) : U.theta C p θ x (c • v) = c * U.theta C p θ x v :=
      map_smul _ _ _
    have hkm (c : ℝ) (v : TangentSpace I p) : C.second p x (c • v) = c * C.second p x v := by
      change -g p _ (c • v) = c * -g p _ v
      rw [map_smul,smul_eq_mul]
      ring
    have hks (v : TangentSpace I p) : C.second p x (normal I g t p - v) =
        C.second p x (normal I g t p) - C.second p x v := by
      change -g p _ (normal I g t p - v) = -g p _ (normal I g t p) - -g p _ v
      rw [map_sub]
      ring
    rw [(U.theta_eq C h ht p θ x _).1,ellBar,hlin,hsm,hks,hkm,hz,hn,hm]
    ring
  refine ⟨h₁,fun hx hu => ?_⟩
  have hW := Coarea.smooth_gradient C.metric.toSmoothMetric hf
  have hσb : SmoothScalar I fun q => σ * U.b q θ := (SmoothScalar.constant σ).mul hb
  have hℓ : (fun q => U.ell q θ) =
      fun q => (σ * U.b q θ) • gradient I g (fun z => u (z,θ)) q := funext fun q => by
    rw [U.gradient_eq h,smul_smul]
    have := (U.b_pos q θ).ne'
    rw [show σ * U.b q θ * (σ * (U.b q θ)⁻¹) = (σ * σ) * (U.b q θ * (U.b q θ)⁻¹) by ring,
      U.sign_sq,mul_inv_cancel₀ this,one_mul,one_smul]
  have hD (v : TangentSpace I p) : C.metric.vectorDerivative (fun q => U.ell q θ) p v =
      (σ * mvfderiv I (fun q => U.b q θ) p v) • gradient I g (fun z => u (z,θ)) p +
        (σ * U.b p θ) • C.metric.vectorDerivative (gradient I g (fun z => u (z,θ))) p v := by
    rw [hℓ]
    have := Optical.Cylinder.derivative_smul C.metric.toSmoothMetric C.atlas hσb hW p v
    rw [scale_deriv hb] at this
    exact this
  have h₂ : g p (gradient I g (fun z => u (z,θ)) p) x = 0 :=
    (C.metric.toSmoothMetric.gradient_pairing _ _ _).trans hu
  have h₃ : U.zeta C p θ x = 1/2 * (σ * U.b p θ * Connection.hessian C.metric.toSmoothMetric
      (fun q => u (q,θ)) p (U.ellBar p θ) x) := by
    rw [zeta,hD,map_add,add_apply,map_smul,smul_apply,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,
      h₂,mul_zero,zero_add]
    rfl
  have h₄ : g p (U.ell p θ) (U.ellBar p θ) = -2 := by
    have hu' := U.N_unit p θ
    have hT' : g p (normal I g t p) (normal I g t p) = -1 := h.unit p
    have hs : g p (normal I g t p) (U.N p θ) = 0 := (C.metric.symm p _ _).trans hNT
    simp only [ell,ellBar,map_add,map_sub,map_smul,add_apply,smul_apply,smul_eq_mul,hNT,hs,hT',hu']
    linear_combination -U.sign_sq
  have h₅ : U.chi C p θ x (U.ellBar p θ) = -2 * (U.b p θ)⁻¹ *
      mvfderiv I (fun q => U.b q θ) p x + σ * U.b p θ * Connection.hessian C.metric.toSmoothMetric
        (fun q => u (q,θ)) p x (U.ellBar p θ) := by
    rw [chi,hD,map_add,add_apply,map_smul,smul_apply,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,
      U.gradient_eq h,map_smul (g p),smul_apply,smul_eq_mul,h₄]
    change _ + σ * U.b p θ * _ = _ + σ * U.b p θ * _
    congr 1
    linear_combination -2 * (U.b p θ)⁻¹ * mvfderiv I (fun q => U.b q θ) p x * U.sign_sq
  rw [h₃,Connection.hessian_symm _ hf,hb.log_deriv p (U.b_pos p θ),← h₁,h₅]
  ring

end Phase

/-- (ii) `H_ik = ∇²u(e_i,e_k) + Σ_l Γ^l_ik q_l`. -/
theorem frameH_eq (u : M × Sphere → ℝ) (p : M) (θ : Sphere) (i k : Fin 3) : frameH C u i k (p,θ) =
    leafHessian C (fun q => u (q,θ)) p (C.e i.succ p) (C.e k.succ p) +
      ∑ l : Fin 3, Gamma C i k l p * frameD C u l.succ (p,θ) := by
  have he : leafHessian C (fun q => u (q,θ)) p (C.e i.succ p) (C.e k.succ p) =
      hessianD C (fun q => u (q,θ)) p (i,k) := by
    simp [leafHessian,C.gram,Connection.sign_succ]
  rw [he]
  change _ = (frameH C u i k (p,θ) - ∑ l : Fin 3, Gamma C i k l p * frameD C u l.succ (p,θ)) + _
  ring

/-- The square sum of the leaf Hessian in any orthonormal frame of spatial vectors. -/
theorem leafHessian_sq (φ : M → ℝ) {p : M} {f : Fin 3 → TangentSpace I p}
    (hf : ∀ a, mvfderiv I t p (f a) = 0)
    (ho : ∀ a b, g p (f a) (f b) = if a = b then 1 else 0) :
    ∑ i, ∑ k, hessianD C φ p (i,k) ^ 2 = ∑ a, ∑ b, leafHessian C φ p (f a) (f b) ^ 2 := by
  let O : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a i => g p (f a) (C.e i.succ p)
  have hO : O * Oᵀ = 1 := by
    ext a b
    rw [Matrix.mul_apply,Matrix.one_apply,← ho]
    conv_rhs => rw [spatial_expand C (hf b)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul]
    exact mul_comm _ _
  have h₁ (i : Fin 3) : ∑ k, hessianD C φ p (i,k) ^ 2 =
      ∑ b, (∑ k, O b k * hessianD C φ p (i,k)) ^ 2 :=
    (sum_sq_rotation hO fun k => hessianD C φ p (i,k)).symm
  have h₂ (b : Fin 3) : ∑ i, (∑ k, O b k * hessianD C φ p (i,k)) ^ 2 =
      ∑ a, leafHessian C φ p (f a) (f b) ^ 2 := by
    rw [← sum_sq_rotation hO fun i => ∑ k, O b k * hessianD C φ p (i,k)]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
  simp only [h₁]
  rw [Finset.sum_comm]
  simp only [h₂]
  exact Finset.sum_comm

namespace Phase

variable {σ : ℝ} {u : M × Sphere → ℝ} (U : Phase I g t σ u)

/-- An orthonormal frame of the tangent plane of a section. -/
structure SectionFrame (_U : Phase I g t σ u) (p : M) (θ : Sphere) (f : Fin 2 → TangentSpace I p) :
    Prop where
  ortho : ∀ A B, g p (f A) (f B) = if A = B then 1 else 0
  time : ∀ A, mvfderiv I t p (f A) = 0
  level : ∀ A, mvfderiv I (fun q => u (q,θ)) p (f A) = 0

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : Time.Domain} {P : J → Type*}
    [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M}
    (h : Coarea.TemporalSlab (V := V) I g J t P j) (ht : SmoothScalar I t)
include U h ht

/-- The square sum of the leaf Hessian of the phase. -/
theorem hessian_sq {p : M} {θ : Sphere} {f : Fin 2 → TangentSpace I p}
    (hf : U.SectionFrame p θ f) : ∑ i, ∑ k, hessianD C (fun q => u (q,θ)) p (i,k) ^ 2 =
      (U.b p θ)⁻¹ ^ 2 * ∑ A, ∑ B, U.theta C p θ (f A) (f B) ^ 2 +
        2 * (U.b p θ)⁻¹ ^ 4 * ∑ A, mvfderiv I (fun q => U.b q θ) p (f A) ^ 2 +
          (U.b p θ)⁻¹ ^ 4 * mvfderiv I (fun q => U.b q θ) p (U.N p θ) ^ 2 := by
  have hN := U.N_tangent h p θ
  have hn (A : Fin 2) : g p (U.N p θ) (f A) = 0 := by
    have := U.deriv_spatial h (θ := θ) (hf.time A)
    rw [hf.level A] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (inv_ne_zero (U.b_pos p θ).ne')
  let F : Fin 3 → TangentSpace I p := ![f 0,f 1,U.N p θ]
  have h₁ : ∀ a, mvfderiv I t p (F a) = 0 := by
    intro a
    fin_cases a
    · exact hf.time 0
    · exact hf.time 1
    · exact hN
  have h₂ : ∀ a b, g p (F a) (F b) = if a = b then 1 else 0 := by
    have hs (A : Fin 2) : g p (f A) (U.N p θ) = 0 := (C.metric.symm p _ _).trans (hn A)
    intro a b
    fin_cases a <;> fin_cases b
    · exact hf.ortho 0 0
    · exact hf.ortho 0 1
    · exact hs 0
    · exact hf.ortho 1 0
    · exact hf.ortho 1 1
    · exact hs 1
    · exact hn 0
    · exact hn 1
    · exact U.N_unit p θ
  have hb (A B : Fin 2) := U.hessian_blocks C h ht (hf.time A) (hf.time B) (hf.level B)
  rw [leafHessian_sq C _ h₁ h₂]
  simp only [Fin.sum_univ_three,Fin.sum_univ_two]
  change (leafHessian C _ p (f 0) (f 0) ^ 2 + leafHessian C _ p (f 0) (f 1) ^ 2 +
      leafHessian C _ p (f 0) (U.N p θ) ^ 2) +
    (leafHessian C _ p (f 1) (f 0) ^ 2 + leafHessian C _ p (f 1) (f 1) ^ 2 +
      leafHessian C _ p (f 1) (U.N p θ) ^ 2) +
    (leafHessian C _ p (U.N p θ) (f 0) ^ 2 + leafHessian C _ p (U.N p θ) (f 1) ^ 2 +
      leafHessian C _ p (U.N p θ) (U.N p θ) ^ 2) = _
  rw [(hb 0 0).1,(hb 0 1).1,(hb 1 0).1,(hb 1 1).1,(hb 0 0).2.1,(hb 1 1).2.1,(hb 0 0).2.2.1,
    (hb 1 1).2.2.1,(hb 0 0).2.2.2]
  ring

/-- (iii) `|H| ≤ b⁻¹|θ| + √2 b⁻²|∇̸b| + b⁻²|N(b)| + b⁻¹|Γ|`. -/
theorem frameH_le {p : M} {θ : Sphere} {f : Fin 2 → TangentSpace I p}
    (hf : U.SectionFrame p θ f) : √(∑ i, ∑ k, frameH C u i k (p,θ) ^ 2) ≤
      (U.b p θ)⁻¹ * √(∑ A, ∑ B, U.theta C p θ (f A) (f B) ^ 2) +
        √2 * (U.b p θ)⁻¹ ^ 2 * √(∑ A, mvfderiv I (fun q => U.b q θ) p (f A) ^ 2) +
          (U.b p θ)⁻¹ ^ 2 * |mvfderiv I (fun q => U.b q θ) p (U.N p θ)| +
            (U.b p θ)⁻¹ * √(∑ i, ∑ k, ∑ l, Gamma C i k l p ^ 2) := by
  have hb := inv_pos.mpr (U.b_pos p θ)
  let G : PiLp 2 fun _ : Fin 3 × Fin 3 => ℝ :=
    WithLp.toLp 2 fun a => ∑ l, Gamma C a.1 a.2 l p * frameD C u l.succ (p,θ)
  let H : PiLp 2 fun _ : Fin 3 × Fin 3 => ℝ := WithLp.toLp 2 fun a => frameH C u a.1 a.2 (p,θ)
  have he : H = hessianD C (fun q => u (q,θ)) p + G := by
    ext a
    change frameH C u a.1 a.2 (p,θ) = (frameH C u a.1 a.2 (p,θ) - ∑ l : Fin 3,
      Gamma C a.1 a.2 l p * frameD C u l.succ (p,θ)) + _
    exact (sub_add_cancel _ _).symm
  have hs (w : PiLp 2 fun _ : Fin 3 × Fin 3 => ℝ) : ‖w‖ = √(∑ i, ∑ k, w (i,k) ^ 2) := by
    rw [array_norm,Fintype.sum_prod_type]
    simp only [Real.norm_eq_abs,sq_abs]
  have h₁ : ‖H‖ ≤ ‖hessianD C (fun q => u (q,θ)) p‖ + ‖G‖ := he ▸ norm_add_le _ _
  have h₂ : ‖G‖ ≤ (U.b p θ)⁻¹ * √(∑ i, ∑ k, ∑ l, Gamma C i k l p ^ 2) := by
    rw [hs]
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
      Finset.sum_nonneg fun l _ => sq_nonneg _),Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hq : ∑ l : Fin 3, frameD C u l.succ (p,θ) ^ 2 = (U.b p θ)⁻¹ ^ 2 := by
      simp only [U.frame_space C h,mul_pow]
      rw [← Finset.mul_sum,U.component_sum C h,mul_one]
    calc (∑ l, Gamma C i k l p * frameD C u l.succ (p,θ)) ^ 2 ≤
          (∑ l, Gamma C i k l p ^ 2) * ∑ l : Fin 3, frameD C u l.succ (p,θ) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = _ := by rw [hq,mul_comm]
  have h₃ : ‖hessianD C (fun q => u (q,θ)) p‖ ≤
      (U.b p θ)⁻¹ * √(∑ A, ∑ B, U.theta C p θ (f A) (f B) ^ 2) +
        √2 * (U.b p θ)⁻¹ ^ 2 * √(∑ A, mvfderiv I (fun q => U.b q θ) p (f A) ^ 2) +
          (U.b p θ)⁻¹ ^ 2 * |mvfderiv I (fun q => U.b q θ) p (U.N p θ)| := by
    rw [hs,U.hessian_sq C h ht hf]
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have ha := Real.sq_sqrt (Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun B _ =>
      sq_nonneg (U.theta C p θ (f A) (f B)) : 0 ≤ ∑ A, ∑ B, U.theta C p θ (f A) (f B) ^ 2)
    have hc := Real.sq_sqrt (Finset.sum_nonneg fun A _ =>
      sq_nonneg (mvfderiv I (fun q => U.b q θ) p (f A)) :
        0 ≤ ∑ A, mvfderiv I (fun q => U.b q θ) p (f A) ^ 2)
    have hd := sq_abs (mvfderiv I (fun q => U.b q θ) p (U.N p θ))
    have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    set x := √(∑ A, ∑ B, U.theta C p θ (f A) (f B) ^ 2)
    set y := √(∑ A, mvfderiv I (fun q => U.b q θ) p (f A) ^ 2)
    set z := |mvfderiv I (fun q => U.b q θ) p (U.N p θ)|
    set β := (U.b p θ)⁻¹
    have hx : 0 ≤ β * x := mul_nonneg hb.le (Real.sqrt_nonneg _)
    have hy : 0 ≤ √2 * β ^ 2 * y := by positivity
    have hz : 0 ≤ β ^ 2 * z := by positivity
    rw [← ha,← hc,← hd]
    have h₄ : (√2 * β ^ 2 * y) ^ 2 = 2 * β ^ 4 * y ^ 2 := by
      rw [mul_pow,mul_pow,h2]
      ring
    nlinarith [mul_nonneg hx hy,mul_nonneg hx hz,mul_nonneg hy hz]
  rw [← hs H]
  linarith

end Phase

/-- On a leaf `θ(x,y) = g(∇_x N,y)` with the connection of the induced metric. -/
theorem second_level {K N : Type*} [TopologicalSpace K] [TopologicalSpace N]
    [ChartedSpace K N] {J : ModelWithCorners ℝ X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Connection.Level I J t s j) {Z : ∀ p : M, TangentSpace I p} (hZ : SmoothField I Z)
    {Y : ∀ q : N, TangentSpace J q} (hY : SmoothField J Y)
    (he : ∀ q, mfderiv J I j q (Y q) = Z (j q)) (q : N) (x y : TangentSpace J q) :
    g (j q) (C.metric.vectorDerivative Z (j q) (mfderiv J I j q x)) (mfderiv J I j q y) =
      inducedField J I j g q ((C.spatial L).vectorDerivative Y q x) y := by
  have hs := C.split_tangent L hY q x
  rw [Connection.Level.tangentDerivative,funext he,C.metric.derivativeAlong_restrict (X := Z)
    (L.smooth.mdifferentiable (by simp) q) hZ] at hs
  have hz : g (j q) (normal I g t (j q)) (mfderiv J I j q y) = 0 := by
    refine C.metric.normal_orthogonal ?_
    have := L.tangent C.metric.toSmoothMetric C.clock C.timelike C.dim q
    exact LinearMap.mem_ker.mp (this ▸ LinearMap.mem_range_self _ y)
  rw [hs,map_sub,sub_apply,map_smul,smul_apply,hz,smul_zero,sub_zero,inducedField_apply]

/-- `θ(x,y) = g(∇_x N,y)` with the leaf field `N` and the connection of the induced metric. -/
theorem Phase.theta_level {σ : ℝ} {u : M × Sphere → ℝ} (U : Phase I g t σ u) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {T : Time.Domain} {P : T → Type*}
    [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)] {e : ∀ r, P r → M}
    (h : Coarea.TemporalSlab (V := V) I g T t P e) (ht : SmoothScalar I t)
    {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Connection.Level I J t s j) (θ : Sphere) (q : N) (x y : TangentSpace J q) :
    U.theta C (j q) θ (mfderiv J I j q x) (mfderiv J I j q y) =
      inducedField J I j g q ((C.spatial L).vectorDerivative
        (fun r => Connection.Level.project J j g r (U.N (j r) θ)) q x) y := by
  obtain ⟨_,hN,_⟩ := U.smooth_fields h ht θ
  refine second_level C L hN (L.smooth_project C.metric.toSmoothMetric
    (C.spatial L).toSmoothMetric hN) (fun r => ?_) q x y
  refine Connection.Level.project_tangent (C.spatial L).toSmoothMetric r _ ?_
  rw [L.tangent C.metric.toSmoothMetric C.clock C.timelike C.dim]
  exact LinearMap.mem_ker.mpr (U.N_tangent h (j r) θ)

end Curvature.Strichartz
