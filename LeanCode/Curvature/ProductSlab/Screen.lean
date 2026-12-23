import Curvature.Atoms.Setting.Arrays
import Curvature.Atoms.Sheet.Gradient
import Curvature.Connection.Cartan.Bracket
import Curvature.ProductSlab.Rotation

/-!
# The screen derivative of the normal derivative

Lemma `st:fm156-1:screen`. For a unit vector `V` tangent to a section, `V(Tφ)` is
`Vⁱ L(eᵢφ) - Nʲ V(eⱼφ)` plus the brackets `Vⁱ([eᵢ,T] - Nʲ[eⱼ,eᵢ])φ`. The brackets are read off the
connection matrices. Each rotation is bounded by its entries above the diagonal, so the
coefficient of `|∂φ|` is `3|A| + |A₀|`. The estimate is pointwise. It is stated for a null face
and for the levels of an optical phase.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Matrix Topology
noncomputable section

namespace Curvature.ProductSlab

open Connection (D Skew lower rot sign sign_succ upperSquares Setting)
open Atoms (arraySq connection spatialConnectionSq)

section Algebra

variable {ι : Type*} [Fintype ι] {d : ℕ}

theorem dot_le (u v : ι → ℝ) : |∑ i, u i * v i| ≤ √(∑ i, u i ^ 2) * √(∑ i, v i ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

theorem matrix_dot_le (K : ι → ι → ℝ) (z v : ι → ℝ) :
    |∑ i, ∑ j, z i * K i j * v j| ≤
      √(∑ i, ∑ j, K i j ^ 2) * √(∑ i, z i ^ 2) * √(∑ i, v i ^ 2) := by
  have h := dot_le (fun p : ι × ι => K p.1 p.2) (fun p => z p.1 * v p.2)
  simp only [Fintype.sum_prod_type] at h
  have h₁ : ∑ i, ∑ j, K i j * (z i * v j) = ∑ i, ∑ j, z i * K i j * v j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h₂ : ∑ i, ∑ j, (z i * v j) ^ 2 = (∑ i, z i ^ 2) * ∑ i, v i ^ 2 := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_pow _ _ _
  rw [h₁,h₂,Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
  rwa [mul_assoc]

/-- A finite family of rotations contracted with a vector in the family index. -/
theorem family_le {r : ι → Matrix (Fin d) (Fin d) ℝ} (hr : ∀ i, (r i)ᵀ = -r i) (w : ι → ℝ)
    (z v : Fin d → ℝ) :
    |∑ k, w k * ∑ i, ∑ j, z i * r k i j * v j| ≤
      √(∑ k, upperSum (r k)) * √(∑ k, w k ^ 2) * √(∑ i, z i ^ 2) * √(∑ i, v i ^ 2) := by
  have hz : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu : 0 ≤ ∑ k, upperSum (r k) := Finset.sum_nonneg fun _ _ => upperSum_nonneg _
  have h : ∑ k, (∑ i, ∑ j, z i * r k i j * v j) ^ 2 ≤
      (∑ k, upperSum (r k)) * ((∑ i, z i ^ 2) * ∑ i, v i ^ 2) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => (skew_pairing_sq (hr k) z v).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (upperSum_nonneg _))
  refine (dot_le w _).trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h)
    (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [Real.sqrt_mul hu,Real.sqrt_mul hz]
  ring

/-- The algebra of the screen estimate for unit vectors `V` and `N`. -/
theorem screen_algebra {K q : Matrix (Fin 3) (Fin 3) ℝ} {r : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hq : qᵀ = -q) (hr : ∀ i, (r i)ᵀ = -r i) {A A₀ : ℝ} (hA : 0 ≤ A) (hA₀ : 0 ≤ A₀)
    (hK : ∑ i, ∑ j, K i j ^ 2 ≤ A ^ 2) (hR : ∑ i, upperSum (r i) ≤ A ^ 2)
    (hQ : upperSum q ≤ A₀ ^ 2) {V N : Fin 3 → ℝ} (hV : ∑ i, V i ^ 2 = 1)
    (hN : ∑ i, N i ^ 2 = 1) (x a l s : Fin 3 → ℝ) (τ : ℝ) :
    ∑ i, V i * l i - ∑ j, N j * s j - (∑ i, V i * a i) * τ -
        ∑ i, ∑ m, V i * (K i m + q m i) * x m -
        (∑ j, N j * ∑ m, ∑ i, x m * r j m i * V i -
          ∑ i, V i * ∑ m, ∑ j, x m * r i m j * N j) ≤
      √(∑ i, l i ^ 2) + √(∑ i, s i ^ 2) + √(∑ i, a i ^ 2) * |τ| +
        (3 * A + A₀) * √(∑ i, x i ^ 2) := by
  have hk : √(∑ i, ∑ j, K i j ^ 2) ≤ A := (Real.sqrt_le_sqrt hK).trans_eq (Real.sqrt_sq hA)
  have hρ : √(∑ i, upperSum (r i)) ≤ A := (Real.sqrt_le_sqrt hR).trans_eq (Real.sqrt_sq hA)
  have hκ : √(upperSum q) ≤ A₀ := (Real.sqrt_le_sqrt hQ).trans_eq (Real.sqrt_sq hA₀)
  have hx := Real.sqrt_nonneg (∑ i, x i ^ 2)
  have h₁ := dot_le V l
  have h₂ := dot_le N s
  have h₃ := dot_le V a
  have h₄ := matrix_dot_le (fun i j => K i j) V x
  have h₅ := skew_pairing hq x V
  have h₆ := family_le hr N x V
  have h₇ := family_le hr V x N
  rw [hV,Real.sqrt_one,one_mul] at h₁ h₃
  rw [hN,Real.sqrt_one,one_mul] at h₂
  rw [hV,Real.sqrt_one,mul_one] at h₄ h₅
  rw [hV,hN,Real.sqrt_one,mul_one,mul_one] at h₆ h₇
  have h₃' : -((∑ i, V i * a i) * τ) ≤ √(∑ i, a i ^ 2) * |τ| :=
    (neg_le_abs _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right h₃ (abs_nonneg _)))
  have he : ∑ i, ∑ m, V i * (K i m + q m i) * x m =
      (∑ i, ∑ m, V i * K i m * x m) + ∑ m, ∑ i, x m * q m i * V i := by
    rw [Finset.sum_comm (f := fun m i => x m * q m i * V i),← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  have b₄ := mul_le_mul_of_nonneg_right hk hx
  have b₅ := mul_le_mul_of_nonneg_right hκ hx
  have b₆ := mul_le_mul_of_nonneg_right hρ hx
  rw [he]
  linarith [le_abs_self (∑ i, V i * l i),neg_le_abs (∑ j, N j * s j),
    neg_le_abs (∑ i, ∑ m, V i * K i m * x m),neg_le_abs (∑ m, ∑ i, x m * q m i * V i),
    neg_le_abs (∑ j, N j * ∑ m, ∑ i, x m * r j m i * V i),
    le_abs_self (∑ i, V i * ∑ m, ∑ j, x m * r i m j * N j)]

private theorem commute_algebra {v n x a P Q : Fin 3 → ℝ} {τ : ℝ} {k q W : Fin 3 → Fin 3 → ℝ}
    {r : Fin 3 → Fin 3 → Fin 3 → ℝ} (h₁ : ∀ i, P i - Q i = a i * τ + ∑ m, (k i m + q m i) * x m)
    (h₂ : ∀ i j, W j i - W i j = ∑ m, (r j m i - r i m j) * x m) :
    ∑ i, v i * Q i = ∑ i, v i * (P i + ∑ j, n j * W j i) - ∑ j, n j * ∑ i, v i * W i j -
      (∑ i, v i * a i) * τ - ∑ i, ∑ m, v i * (k i m + q m i) * x m -
      (∑ j, n j * ∑ m, ∑ i, x m * r j m i * v i - ∑ i, v i * ∑ m, ∑ j, x m * r i m j * n j) := by
  simp only [Fin.sum_univ_three] at *
  linear_combination -(v 0) * h₁ 0 - (v 1) * h₁ 1 - (v 2) * h₁ 2 -
    v 0 * n 0 * h₂ 0 0 - v 0 * n 1 * h₂ 0 1 - v 0 * n 2 * h₂ 0 2 -
    v 1 * n 0 * h₂ 1 0 - v 1 * n 1 * h₂ 1 1 - v 1 * n 2 * h₂ 1 2 -
    v 2 * n 0 * h₂ 2 0 - v 2 * n 1 * h₂ 2 1 - v 2 * n 2 * h₂ 2 2

end Algebra

section Frame

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t) {p : M}

/-- The independent entries of a lowered skew matrix are its boosts and the entries of its
rotation above the diagonal. -/
theorem upperSquares_split (A : Connection.Mat) :
    upperSquares (lower A) = ∑ j : Fin 3, lower A 0 j.succ ^ 2 + upperSum (rot A) := by
  rw [upperSquares,Fin.sum_univ_succ]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succ]
    simp only [Fin.not_lt_zero,if_false,zero_add,Fin.succ_lt_succ_iff,lower,Matrix.of_apply,
      sign_succ,one_mul]
    rfl

theorem rotation_skew (X : TangentSpace I p) : (rot (C.Aform p X))ᵀ = -rot (C.Aform p X) := by
  ext i j
  exact (C.skew_entries p X).2.1 j i

/-- `|A|²` is the square sum of the second form and of the spatial rotations. -/
theorem spatialConnectionSq_split (p : M) :
    spatialConnectionSq C p = C.normSqK p + ∑ i, upperSum (C.r i p) := by
  rw [spatialConnectionSq,Setting.normSqK,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [connection,upperSquares_split]
  exact congrArg (· + _) (Finset.sum_congr rfl fun j _ => by rw [(C.spatial_boost i j p).2.2])

/-- `|A₀|²` is the square sum of the acceleration and of the temporal rotation. -/
theorem temporalConnectionSq_split (p : M) :
    upperSquares (connection C 0 p) = C.normSqA p + upperSum (C.q p) := by
  rw [connection,upperSquares_split,Setting.normSqA]
  exact congrArg (· + _) (Finset.sum_congr rfl fun j _ => by
    rw [(C.temporal_boost j p).2.2,neg_sq])

theorem frame_expand {u : TangentSpace I p} (hu : g p (C.e 0 p) u = 0) :
    u = ∑ i : Fin 3, g p u (C.e i.succ p) • C.e i.succ p := by
  have h := C.decompose p u
  rw [Fin.sum_univ_succ,C.metric.symm p u (C.e 0 p),hu,mul_zero,zero_smul,zero_add] at h
  simpa only [sign_succ,one_mul] using h

theorem frame_apply {u : TangentSpace I p} (hu : g p (C.e 0 p) u = 0)
    (L : TangentSpace I p →L[ℝ] ℝ) :
    L u = ∑ i : Fin 3, g p u (C.e i.succ p) * L (C.e i.succ p) := by
  conv_lhs => rw [frame_expand C hu]
  simp only [map_sum,map_smul,smul_eq_mul]

theorem frame_dot {u : TangentSpace I p} (hu : g p (C.e 0 p) u = 0) (v : TangentSpace I p) :
    g p u v = ∑ i : Fin 3, g p u (C.e i.succ p) * g p v (C.e i.succ p) := by
  rw [C.metric.symm p u v]
  exact frame_apply C hu (g p v)

theorem frame_square {u : TangentSpace I p} (hu : g p (C.e 0 p) u = 0) :
    g p u u = ∑ i : Fin 3, g p u (C.e i.succ p) ^ 2 := by
  simpa only [sq] using frame_dot C hu u

/-- The scalar action of the brackets of the frame. -/
theorem frame_commutator {φ : M → ℝ} (hφ : SmoothScalar I φ) (μ ν : Fin 4) (p : M) :
    D I (C.e μ) (D I (C.e ν) φ) p - D I (C.e ν) (D I (C.e μ) φ) p =
      ∑ l, C.structureCoeff μ ν l p * D I (C.e l) φ p := by
  have h : D I (Connection.bracket C.metric.toSmoothMetric (C.e μ) (C.e ν)) φ p =
      Connection.operatorComm (D I (C.e μ)) (D I (C.e ν)) φ p :=
    Connection.bracket_action C.metric.toSmoothMetric (C.smooth μ) (C.smooth ν) hφ p
  rw [Connection.D,C.bracket_frame] at h
  simp only [map_sum,map_smul,smul_eq_mul] at h
  exact h.symm

/-- The length of the gradient of `f` at `p` orthogonal to the slice normal and to `N`. -/
def screenLength (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t f : M → ℝ) (p : M)
    (N : TangentSpace I p) : ℝ :=
  let Z := Atoms.spatialGradient I g t f p - g p (Atoms.spatialGradient I g t f p) N • N
  √(g p Z Z)

section Screen

variable {N : TangentSpace I p} (hT : g p (C.e 0 p) N = 0) (hN : g p N N = 1)
include C hT hN

/-- The screen gradient is tangent to the screen and represents the differential there. -/
theorem screen_properties (f : M → ℝ) :
    let Z := Atoms.spatialGradient I g t f p - g p (Atoms.spatialGradient I g t f p) N • N
    g p (C.e 0 p) Z = 0 ∧ g p N Z = 0 ∧
      ∀ V, g p (C.e 0 p) V = 0 → g p N V = 0 → g p Z V = mvfderiv I f p V := by
  intro Z
  have hZ : g p (C.e 0 p) (Atoms.spatialGradient I g t f p) = 0 := by
    rw [C.e_zero]
    exact Atoms.spatial_time C.metric.toSmoothMetric f p (C.timelike p)
  refine ⟨?_,?_,fun V hV hV' => ?_⟩
  · rw [map_sub,map_smul,hZ,hT,smul_zero,sub_zero]
  · rw [map_sub,map_smul,hN,smul_eq_mul,mul_one,C.metric.symm p N,sub_self]
  · rw [map_sub (g p),sub_apply,map_smul (g p),smul_apply,hV',smul_zero,sub_zero]
    exact Atoms.spatial_pair C.metric.toSmoothMetric f p V (by rwa [← C.e_zero])

theorem screen_derivative_le (f : M → ℝ) {V : TangentSpace I p} (hV : g p (C.e 0 p) V = 0)
    (hV' : g p N V = 0) (h₁ : g p V V = 1) : |mvfderiv I f p V| ≤ screenLength I g t f p N := by
  obtain ⟨hZ,-,hd⟩ := screen_properties C hT hN f
  rw [← hd V hV hV',frame_dot C hZ]
  refine (dot_le _ _).trans_eq ?_
  rw [← frame_square C hZ,← frame_square C hV,h₁,Real.sqrt_one,mul_one]
  rfl

/-- The screen gradient is the derivative along a unit vector, unless it vanishes. -/
theorem screen_unit {f : M → ℝ} (h₀ : screenLength I g t f p N ≠ 0) :
    ∃ V : TangentSpace I p, g p (C.e 0 p) V = 0 ∧ g p N V = 0 ∧ g p V V = 1 ∧
      mvfderiv I f p V = screenLength I g t f p N := by
  obtain ⟨hZ,hZ',hd⟩ := screen_properties C hT hN f
  let Z := Atoms.spatialGradient I g t f p - g p (Atoms.spatialGradient I g t f p) N • N
  let c := screenLength I g t f p N
  have hc : c * c = g p Z Z := Real.mul_self_sqrt (by
    rw [frame_square C hZ]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨c⁻¹ • Z,?_,?_,?_,?_⟩
  · rw [map_smul,hZ,smul_zero]
  · rw [map_smul,hZ',smul_zero]
  · rw [map_smul (g p),smul_apply,map_smul,smul_eq_mul,smul_eq_mul,← hc,
      inv_mul_cancel_left₀ (show c ≠ 0 from h₀),inv_mul_cancel₀ (show c ≠ 0 from h₀)]
  · rw [map_smul,← hd Z hZ hZ',← hc,smul_eq_mul]
    exact inv_mul_cancel_left₀ h₀ c

/-- **Lemma** `st:fm156-1:screen` at one point, for every unit spatial vector `N`. -/
theorem screen_core {φ : M → ℝ} (hφ : SmoothScalar I φ) :
    screenLength I g t (C.T φ) p N ≤
      √(∑ i, mvfderiv I (fun q => C.d φ q i) p (C.e 0 p + N) ^ 2) +
      √(∑ i, screenLength I g t (fun q => C.d φ q i) p N ^ 2) +
      √(C.normSqA p) * |C.T φ p| +
      (3 * √(spatialConnectionSq C p) + √(upperSquares (connection C 0 p))) *
        √(arraySq (C.d φ p)) := by
  have hA : 0 ≤ spatialConnectionSq C p := by
    rw [spatialConnectionSq_split]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => upperSum_nonneg _)
  have hA₀ : 0 ≤ upperSquares (connection C 0 p) := by
    rw [temporalConnectionSq_split]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (upperSum_nonneg _)
  by_cases h₀ : screenLength I g t (C.T φ) p N = 0
  · refine h₀.trans_le (add_nonneg (add_nonneg (add_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)))
      (mul_nonneg (add_nonneg (mul_nonneg zero_le_three (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
  obtain ⟨V,hV,hV',h₁,hd⟩ := screen_unit C hT hN h₀
  let v (i : Fin 3) := g p V (C.e i.succ p)
  let n (i : Fin 3) := g p N (C.e i.succ p)
  let W (j i : Fin 3) := D I (C.e j.succ) (D I (C.e i.succ) φ) p
  have hs : ∀ i, mvfderiv I (fun q => C.d φ q i) p (C.e 0 p + N) =
      D I (C.e 0) (D I (C.e i.succ) φ) p + ∑ j, n j * W j i := fun i => by
    rw [map_add,frame_apply C hT]
    rfl
  have hw : ∀ j, mvfderiv I (fun q => C.d φ q j) p V = ∑ i, v i * W i j := fun j =>
    frame_apply C hV _
  have hq : mvfderiv I (C.T φ) p V = ∑ i, v i * D I (C.e i.succ) (D I (C.e 0) φ) p :=
    frame_apply C hV _
  have e₁ (i : Fin 3) : D I (C.e 0) (D I (C.e i.succ) φ) p - D I (C.e i.succ) (D I (C.e 0) φ) p =
      C.a i p * C.T φ p + ∑ m, (C.k i m p + C.q p m i) * C.d φ p m := by
    rw [frame_commutator C hφ,Fin.sum_univ_succ,(C.temporal_structure i p).1]
    simp only [(C.temporal_structure i p).2]
    rfl
  have e₂ (i j : Fin 3) : W j i - W i j = ∑ m, (C.r j p m i - C.r i p m j) * C.d φ p m := by
    refine (frame_commutator C hφ j.succ i.succ p).trans ?_
    rw [Fin.sum_univ_succ,(C.spatial_structure j i p).1,zero_mul,zero_add]
    simp only [(C.spatial_structure j i p).2]
    rfl
  have hv : ∑ i, v i ^ 2 = 1 := (frame_square C hV).symm.trans h₁
  have hn : ∑ i, n i ^ 2 = 1 := (frame_square C hT).symm.trans hN
  have hK : ∑ i, ∑ j, C.k i j p ^ 2 ≤ √(spatialConnectionSq C p) ^ 2 := by
    rw [Real.sq_sqrt hA,spatialConnectionSq_split]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => upperSum_nonneg _)
  have hR : ∑ i, upperSum (C.r i p) ≤ √(spatialConnectionSq C p) ^ 2 := by
    rw [Real.sq_sqrt hA,spatialConnectionSq_split]
    exact le_add_of_nonneg_left
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hQ : upperSum (C.q p) ≤ √(upperSquares (connection C 0 p)) ^ 2 := by
    rw [Real.sq_sqrt hA₀,temporalConnectionSq_split]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have H := screen_algebra (K := .of fun i j => C.k i j p) (rotation_skew C _)
    (fun i => rotation_skew C (C.e i.succ p)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hK hR hQ
    hv hn (C.d φ p) (fun i => C.a i p) (fun i => mvfderiv I (fun q => C.d φ q i) p (C.e 0 p + N))
    (fun j => mvfderiv I (fun q => C.d φ q j) p V) (C.T φ p)
  have hb : √(∑ j, mvfderiv I (fun q => C.d φ q j) p V ^ 2) ≤
      √(∑ j, screenLength I g t (fun q => C.d φ q j) p N ^ 2) :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ =>
      sq_le_sq' (neg_le_of_abs_le (screen_derivative_le C hT hN _ hV hV' h₁))
        (le_of_abs_le (screen_derivative_le C hT hN _ hV hV' h₁)))
  have hi : mvfderiv I (C.T φ) p V = _ :=
    hq.trans (commute_algebra (n := n) (a := fun i => C.a i p) (k := fun i m => C.k i m p)
      (r := fun i => C.r i p) e₁ e₂)
  simp only [← hs,← hw] at hi
  exact hd.symm.trans_le (hi.trans_le (H.trans
    (add_le_add (add_le_add (add_le_add le_rfl hb) le_rfl) le_rfl)))

end Screen

section Faces

variable {φ : M → ℝ} (hφ : SmoothScalar I φ)
include hφ

/-- **Lemma** `st:fm156-1:screen`, on a null face with the sections of its clock. The coefficient
`C.a i` is `eᵢ log n` by `Connection.Setting.acceleration_log`. -/
theorem screen_face {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 3) F]
    [IsManifold (𝓡∂ 3) ∞ F] {j : F → M} {a b : ℝ} (h : Atoms.NullFace I g t a b j) (z : F) :
    h.sectionGradient (C.T φ ∘ j) z ≤
      √(arraySq (h.generatorArray (C.d φ) z)) + √(h.screenArraySq (C.d φ) z) +
      √(C.normSqA (j z)) * |C.T φ (j z)| +
      (3 * √(spatialConnectionSq C (j z)) + √(upperSquares (connection C 0 (j z)))) *
        √(arraySq (C.d φ (j z))) := by
  obtain ⟨hT,hN,-⟩ := h.normal_field z
  have hd (i : Fin 3) : SmoothScalar I (fun q => C.d φ q i) := hφ.directional (C.smooth i.succ)
  have hT' : SmoothScalar I (C.T φ) := hφ.directional (C.smooth 0)
  have H := screen_core C (p := j z) (N := h.Nfield z) (by rw [C.e_zero]; exact hT) hN hφ
  have hL : C.e 0 (j z) + h.Nfield z = h.L z := by
    rw [C.e_zero]
    exact add_sub_cancel _ _
  rw [hL] at H
  refine (h.sectionGradient_eq hT' z).trans_le (H.trans_eq ?_)
  have h₁ : ∑ i, mvfderiv I (fun q => C.d φ q i) (j z) (h.L z) ^ 2 =
      arraySq (h.generatorArray (C.d φ) z) :=
    Finset.sum_congr rfl fun i _ => by rw [h.generatorArray_apply hd]
  have h₂ : ∑ i, screenLength I g t (fun q => C.d φ q i) (j z) (h.Nfield z) ^ 2 =
      h.screenArraySq (C.d φ) z :=
    Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (h.sectionGradient_eq (hd i) z).symm
  rw [h₁,h₂]

/-- The same estimate at every point of the slab for the levels of an optical phase. -/
theorem screen_phase {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : Time.Domain}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M}
    {u : M → ℝ} (h : Coarea.NullSetting (V := V) I g J t P j u) (p : M) :
    h.angularLength (C.T φ) p ≤
      √(∑ i, mvfderiv I (fun q => C.d φ q i) p (h.L p) ^ 2) +
      √(∑ i, h.angularLength (fun q => C.d φ q i) p ^ 2) +
      √(C.normSqA p) * |C.T φ p| +
      (3 * √(spatialConnectionSq C p) + √(upperSquares (connection C 0 p))) *
        √(arraySq (C.d φ p)) := by
  have hT : g p (C.e 0 p) (h.N p) = 0 := by
    rw [C.e_zero]
    exact h.N_perp p
  have H := screen_core C hT (h.N_unit p) hφ
  rw [C.e_zero] at H
  exact H

end Faces
end Frame
end Curvature.ProductSlab
