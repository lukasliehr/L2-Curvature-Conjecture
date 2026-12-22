import Curvature.Optical.Cylinder.Twisted.Normal

/-!
# Pointwise size of the electric source

For `st:first-optical:twisted` evaluate the source
$H=k^2-n^{-1}\nabla^2n$ on arbitrary unit slice vectors and bound it
by the square sums in the given orthonormal frame.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section
namespace Curvature.Connection.Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t) (p : M)

local notation "∇" => C.metric.vectorDerivative
local notation "ν" => normal I g t

/-- The square sum of the leaf Hessian of the lapse. -/
def hessianSize : ℝ := √(∑ i, ∑ j, C.spatialHessian (lapse I g t) i j p ^ 2)

theorem spatial_expand {X : TangentSpace I p} (h : g p (ν p) X = 0) :
    X = ∑ i : Fin 3, g p X (C.e i.succ p) • C.e i.succ p := by
  have hz : g p X (C.e 0 p) = 0 := by rw [C.e_zero,C.metric.symm,h]
  conv_lhs => rw [C.decompose p X,Fin.sum_univ_succ,hz]
  simp only [sign_succ,one_mul,mul_zero,zero_smul,zero_add]

theorem spatial_unit {X : TangentSpace I p} (h : g p (ν p) X = 0) (h₁ : g p X X = 1) :
    ∑ i : Fin 3, g p X (C.e i.succ p) ^ 2 = 1 := by
  rw [← h₁]
  conv_rhs => rw [C.spatial_expand p h]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hg (j : Fin 3) : g p (C.e j.succ p) (C.e i.succ p) = if j = i then 1 else 0 := by
    rw [C.gram,sign_succ]
    simp only [Fin.succ_inj]
  simp only [hg,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,sq]

theorem bilinear_expand (B : TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ] ℝ)
    {X Z : TangentSpace I p} (hX : g p (ν p) X = 0) (hZ : g p (ν p) Z = 0) :
    B X Z = ∑ i : Fin 3, ∑ j : Fin 3, g p X (C.e i.succ p) * g p Z (C.e j.succ p) *
      B (C.e i.succ p) (C.e j.succ p) := by
  conv_lhs => rw [C.spatial_expand p hX,C.spatial_expand p hZ]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem unit_bound {x y : Fin 3 → ℝ} (hx : ∑ i, x i ^ 2 = 1) (hy : ∑ i, y i ^ 2 = 1)
    (B : Fin 3 → Fin 3 → ℝ) : |∑ i, ∑ j, x i * y j * B i j| ≤ √(∑ i, ∑ j, B i j ^ 2) := by
  apply Real.abs_le_sqrt
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun q => x q.1 * y q.2) (fun q => B q.1 q.2)
  have hs : ∑ q : Fin 3 × Fin 3, (x q.1 * y q.2) ^ 2 = 1 := by
    simp only [Fintype.sum_prod_type,mul_pow,← Finset.mul_sum,← Finset.sum_mul,hx,hy,one_mul]
  rw [hs,one_mul,Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  exact h

def secondL : TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Z => g p (∇ ν p X) Z)
    (fun X Y Z => by simp only [map_add,add_apply])
    (fun c X Y => by simp only [map_smul,smul_apply])
    (fun X Y Z => by simp only [map_add])
    (fun c X Y => by simp only [map_smul])

/-- One normal derivative tested with unit slice vectors. -/
theorem normal_bound {X Z : TangentSpace I p} (hX : g p (ν p) X = 0) (hZ : g p (ν p) Z = 0)
    (hX₁ : g p X X = 1) (hZ₁ : g p Z Z = 1) : |g p (∇ ν p X) Z| ≤ √(C.normSqK p) := by
  have he (i j : Fin 3) : C.secondL p (C.e i.succ p) (C.e j.succ p) = -C.k i j p := (neg_neg _).symm
  change |C.secondL p X Z| ≤ _
  rw [C.bilinear_expand p _ hX hZ]
  simp only [he,mul_neg,Finset.sum_neg_distrib,abs_neg]
  exact unit_bound (C.spatial_unit p hX hX₁) (C.spatial_unit p hZ hZ₁) _

theorem normal_symm {X Z : TangentSpace I p} (hX : g p (ν p) X = 0) (hZ : g p (ν p) Z = 0) :
    g p (∇ ν p X) Z = g p (∇ ν p Z) X := by
  have he (i j : Fin 3) : C.secondL p (C.e i.succ p) (C.e j.succ p) = -C.k i j p := (neg_neg _).symm
  change C.secondL p X Z = C.secondL p Z X
  rw [C.bilinear_expand p _ hX hZ,C.bilinear_expand p _ hZ hX,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [he,he,C.k_symm j i]
  ring

theorem acceleration_bound {Z : TangentSpace I p} (hZ : g p (ν p) Z = 0) (hZ₁ : g p Z Z = 1) :
    |g p (C.acceleration p) Z| ≤ √(C.normSqA p) := by
  have h : g p (C.acceleration p) Z = ∑ i, g p Z (C.e i.succ p) * C.a i p := by
    conv_lhs => rw [C.spatial_expand p hZ]
    simp only [map_sum,map_smul,smul_eq_mul]
    rfl
  rw [h]
  apply Real.abs_le_sqrt
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
    (fun i => g p Z (C.e i.succ p)) (fun i => C.a i p)
  rwa [C.spatial_unit p hZ hZ₁,one_mul] at h

/-- The derivative of the acceleration on the frame. -/
theorem acceleration_deriv (i j : Fin 3) :
    g p (∇ C.acceleration p (C.e i.succ p)) (C.e j.succ p) = C.nablaA i j p := by
  have h := C.metric.pair_deriv (X := C.acceleration) (Y := C.e j.succ) C.smooth_acceleration
    (C.smooth j.succ) p (C.e i.succ p)
  have hz : g p (C.acceleration p) (C.e 0 p) = 0 := by rw [C.e_zero,C.acceleration_orthogonal]
  have hr : g p (C.acceleration p) (∇ (C.e j.succ) p (C.e i.succ p)) =
      ∑ l, C.r i p l j * C.a l p := by
    rw [C.derivative_frame,Fin.sum_univ_succ,map_add,map_smul,hz,smul_zero,zero_add,map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul,smul_eq_mul]; rfl
  rw [hr] at h
  rw [nablaA]
  exact eq_sub_of_add_eq h.symm

/-- The electric source $H(X,Z)$. -/
def source : TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Z => g p (∇ ν p (∇ ν p X)) Z - g p (∇ C.acceleration p X) Z -
      g p (C.acceleration p) X * g p (C.acceleration p) Z)
    (fun X Y Z => by simp only [map_add,add_apply]; ring)
    (fun c X Y => by simp only [map_smul,smul_apply,smul_eq_mul]; ring)
    (fun X Y Z => by simp only [map_add]; ring)
    (fun c X Y => by simp only [map_smul,smul_eq_mul]; ring)

theorem source_apply (X Z : TangentSpace I p) : C.source p X Z =
    g p (∇ ν p (∇ ν p X)) Z - g p (∇ C.acceleration p X) Z -
      g p (C.acceleration p) X * g p (C.acceleration p) Z := rfl

theorem source_entry (i j : Fin 3) : C.source p (C.e i.succ p) (C.e j.succ p) =
    C.kSq i j p - (lapse I g t p)⁻¹ * C.spatialHessian (lapse I g t) i j p := by
  have hn : lapse I g t p ≠ 0 := (lapse_pos (C.timelike p)).ne'
  have hk : g p (∇ ν p (∇ ν p (C.e i.succ p))) (C.e j.succ p) = C.kSq i j p := by
    conv_lhs => rw [C.normal_expansion p (C.e i.succ p)]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ => by
      change -C.k i l p * _ = C.k i l p * -g p (∇ ν p (C.e l.succ p)) (C.e j.succ p)
      ring
  rw [source_apply,hk,C.acceleration_deriv,C.lapse_hessian,inv_mul_cancel_left₀ hn]
  change _ - _ - C.a i p * C.a j p = _
  ring

theorem kSq_bound : √(∑ i, ∑ j, C.kSq i j p ^ 2) ≤ C.normSqK p := by
  have hp : 0 ≤ C.normSqK p := by unfold normSqK; positivity
  rw [Real.sqrt_le_left hp]
  have h (i j : Fin 3) : C.kSq i j p ^ 2 ≤ (∑ l, C.k i l p ^ 2) * ∑ l, C.k j l p ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
      (fun l => C.k i l p) (fun l => C.k l j p)
    simpa only [C.k_symm _ j,kSq] using h
  calc
    _ ≤ ∑ i, ∑ j, (∑ l, C.k i l p ^ 2) * ∑ l, C.k j l p ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = _ := by rw [sq,normSqK,Finset.sum_mul_sum]

theorem source_bound (hn : 1/2 ≤ lapse I g t p) {X Z : TangentSpace I p}
    (hX : g p (ν p) X = 0) (hZ : g p (ν p) Z = 0) (hX₁ : g p X X = 1) (hZ₁ : g p Z Z = 1) :
    |C.source p X Z| ≤ C.normSqK p + 2 * C.hessianSize p := by
  have hx := C.spatial_unit p hX hX₁
  have hz := C.spatial_unit p hZ hZ₁
  have hp : 0 < lapse I g t p := lapse_pos (C.timelike p)
  have hi : (lapse I g t p)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hp (by norm_num)]
    linarith
  have h : C.source p X Z =
      (∑ i : Fin 3, ∑ j : Fin 3, g p X (C.e i.succ p) * g p Z (C.e j.succ p) * C.kSq i j p) -
        (lapse I g t p)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, g p X (C.e i.succ p) * g p Z (C.e j.succ p) *
          C.spatialHessian (lapse I g t) i j p := by
    rw [C.bilinear_expand p _ hX hZ]
    simp only [source_entry,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  refine (abs_sub _ _).trans (add_le_add ((unit_bound hx hz _).trans (C.kSq_bound p)) ?_)
  rw [abs_mul,abs_of_pos (inv_pos.mpr hp)]
  exact mul_le_mul hi (unit_bound hx hz _) (abs_nonneg _) (by norm_num)

end Curvature.Connection.Setting
