import Curvature.Coulomb.Canonical.Family
import Curvature.Coulomb.Canonical.Ricci

/-!
# The connection of the canonical columns

For `st:coulomb:canonical-lemma`. With `P(M) = M^{-1/2}` one has `D_i E = DP(g)[D_i g]` and
`Γ_i = Eᵀ g (D_i E + G_i E)`, where the matrix `G_i` of the Christoffel symbols is `g⁻¹` times a
linear function of `Dg`. So both have the form `L(g)[Dg]` with a smooth family of linear maps. The
covariant derivative of `Γ` subtracts a contraction of `Γ` with the symbols.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Function
open scoped ENNReal ContDiff Topology Manifold Matrix Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Canonical

open Chart (christoffel)
open CoordinateDensity (matrix form metric_on)
open Harmonic (X)
open Sobolev (axis classicalGradient Gradient)

local notation "I" => 𝓘(ℝ, X)

/-! ### The families of linear maps -/

/-- The derivatives of the inverse square root. -/
def rootSlope (G : Mat₃) (D : Gradient 3 Mat₃) : Gradient 3 Mat₃ :=
  WithLp.toLp 2 fun i => fderiv ℝ rootMap G (D i)

/-- The part of the symbols that is linear in the derivatives, in columns. -/
def koszulMatrix (i : Fin 3) (D : Gradient 3 Mat₃) : Mat₃ :=
  Matrix.of fun l q => koszulArray i q D l

/-- The rotational one-form of the columns on the axes. -/
def connectionMap (G : Mat₃) (D : Gradient 3 Mat₃) : Slots 1 Mat₃ :=
  WithLp.toLp 2 fun J => rootMap G * G *
    (fderiv ℝ rootMap G (D (J 0)) + inverseMap G * koszulMatrix (J 0) D * rootMap G)

theorem koszulMatrix_add (i : Fin 3) (D D' : Gradient 3 Mat₃) :
    koszulMatrix i (D + D') = koszulMatrix i D + koszulMatrix i D' :=
  Matrix.ext fun l q => congrArg (fun v : X => v l) (map_add (koszulArray i q) D D')

theorem koszulMatrix_smul (i : Fin 3) (c : ℝ) (D : Gradient 3 Mat₃) :
    koszulMatrix i (c • D) = c • koszulMatrix i D :=
  Matrix.ext fun l q => congrArg (fun v : X => v l) (map_smul (koszulArray i q) c D)

theorem slope_smooth (H : Mat₃) : ContDiffOn ℝ ∞ (fun G => fderiv ℝ rootMap G H) positive :=
  (rootMap_smooth.fderiv_of_isOpen positive_open (by simp)).clm_apply contDiffOn_const

theorem rootSlope_family : LinearFamily positive rootSlope where
  linear G :=
    { map_add := fun D D' => PiLp.ext fun i => map_add (fderiv ℝ rootMap G) (D i) (D' i)
      map_smul := fun c D => PiLp.ext fun i => map_smul (fderiv ℝ rootMap G) c (D i) }
  smooth D := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => Mat₃).symm.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i => slope_smooth (D i))

theorem connectionMap_family : LinearFamily positive connectionMap where
  linear G :=
    { map_add := fun D D' => PiLp.ext fun J => by
        change rootMap G * G * (fderiv ℝ rootMap G (D (J 0) + D' (J 0)) +
            inverseMap G * koszulMatrix (J 0) (D + D') * rootMap G) =
          rootMap G * G * (fderiv ℝ rootMap G (D (J 0)) +
              inverseMap G * koszulMatrix (J 0) D * rootMap G) +
            rootMap G * G * (fderiv ℝ rootMap G (D' (J 0)) +
              inverseMap G * koszulMatrix (J 0) D' * rootMap G)
        rw [map_add, koszulMatrix_add]
        simp only [mul_add, add_mul]
        abel
      map_smul := fun c D => PiLp.ext fun J => by
        change rootMap G * G * (fderiv ℝ rootMap G (c • D (J 0)) +
            inverseMap G * koszulMatrix (J 0) (c • D) * rootMap G) =
          c • (rootMap G * G * (fderiv ℝ rootMap G (D (J 0)) +
              inverseMap G * koszulMatrix (J 0) D * rootMap G))
        rw [map_smul, koszulMatrix_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
          Matrix.mul_smul] }
  smooth D := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 1 → Fin 3 => Mat₃).symm.contDiff
    |>.comp_contDiffOn (contDiffOn_pi.mpr fun J => (rootMap_smooth.mul contDiffOn_id).mul
      ((slope_smooth (D (J 0))).add ((inverseMap_smooth.mul contDiffOn_const).mul rootMap_smooth)))

/-! ### The derivatives and the connection of the columns -/

variable {g : BilinearField I X} (hg : IsRiemannian I g) (h : ∀ x, matrix g x ∈ band)
include hg h

/-- `D_i E = DP(g)[D_i g]`. -/
theorem columns_gradient (x : X) :
    classicalGradient (fun y => frameArray fun j => columns g j y) x =
      value rootSlope (matrix g) x := by
  refine PiLp.ext fun i => ?_
  have h₁ : DifferentiableAt ℝ rootMap (matrix g x) :=
    (rootMap_smooth.contDiffAt (positive_open.mem_nhds (band_positive (h x)))).differentiableAt
      (by simp)
  have h₂ : DifferentiableAt ℝ (matrix g) x := (matrix_smooth hg).differentiable (by simp) x
  exact DFunLike.congr_fun (h₁.hasFDerivAt.comp x h₂.hasFDerivAt).fderiv (axis i)

/-- `Γ_i = Eᵀ g (D_i E + G_i E)`. -/
theorem columns_connection (x : X) : slotArray (rotational hg.toSmoothMetric (columns g)) x =
    value connectionMap (matrix g) x := by
  refine PiLp.ext fun J => ?_
  have hJ : (tupleAxis J : Fin 1 → X) = tupleAxis fun _ => J 0 :=
    funext fun j => by rw [Fin.fin_one_eq_zero j]; rfl
  have hs : (frameArray fun q => christoffel (form g) x (axis (J 0)) (axis q)) =
      inverseMap (matrix g x) * koszulMatrix (J 0) (classicalGradient (matrix g) x) := by
    ext l q
    rw [inverseMap_symm (matrix_symm hg x)]
    change (christoffel (form g) x (axis (J 0)) (axis q)) l = _
    rw [christoffel_koszul hg]
    rfl
  have hd : fderiv ℝ (fun y => frameArray fun j => columns g j y) x (axis (J 0)) =
      fderiv ℝ rootMap (matrix g x) (classicalGradient (matrix g) x (J 0)) :=
    congrArg (fun D : Gradient 3 Mat₃ => D (J 0)) (columns_gradient hg h x)
  rw [slotArray_apply, hJ, rotational_axis hg x (columns_smooth hg h) (J 0), hs, hd,
    frameArray_columns, rootMap_symm (band_positive (h x))]
  rfl

theorem connection_smooth : Smooth (rotational hg.toSmoothMetric (columns g)) :=
  rotational_smooth hg (columns_frame hg h)

omit h in
/-- The Christoffel symbols on the axes. -/
theorem symbol_le (h : ∀ x, matrix g x ∈ band) (x : X) (i j p : Fin 3) :
    |christoffel (form g) x (axis i) (axis j) p| ≤ 3 * ‖classicalGradient (matrix g) x‖ := by
  have h₁ := Initial.christoffel_le (metric_on hg) (mem_univ x) (metric_sizes hg h x)
    (axis i) (axis j)
  rw [Sobolev.norm_axis, Sobolev.norm_axis, mul_one, mul_one] at h₁
  exact (PiLp.norm_apply_le (christoffel (form g) x (axis i) (axis j)) p).trans h₁

omit hg h in
theorem array_le {κ V : Type*} [Fintype κ] [NormedAddCommGroup V] (v : PiLp 2 fun _ : κ => V)
    {c : ℝ} (hc : 0 ≤ c) (hv : ∀ k, ‖v k‖ ≤ c) : ‖v‖ ≤ Fintype.card κ * c := by
  rw [PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  refine (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hv k) 2).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg c)
  exact_mod_cast Nat.le_self_pow two_ne_zero _

/-- The covariant derivative of a one-form in terms of its coordinate array. -/
theorem covariant_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {U : Field X V 1} (hU : Smooth U) (x : X) :
    ‖slotArray (cov hg.toSmoothMetric U) x‖ ≤ 9 * (‖classicalGradient (slotArray U) x‖ +
      9 * (‖classicalGradient (matrix g) x‖ * ‖slotArray U x‖)) := by
  have hc : (Fintype.card (Fin 2 → Fin 3) : ℝ) = 9 := by simp
  refine (array_le _ (c := ‖classicalGradient (slotArray U) x‖ +
    9 * (‖classicalGradient (matrix g) x‖ * ‖slotArray U x‖)) (by positivity)
      fun K => ?_).trans_eq (by rw [hc])
  let K' : Fin 1 → Fin 3 := Fin.tail K
  have hK : (tupleAxis K : Fin 2 → X) = Fin.cons (axis (K 0)) (tupleAxis K') := by
    refine funext fun j => ?_
    refine Fin.cases ?_ (fun j => ?_) j <;> rfl
  rw [slotArray_apply, hK]
  refine (congrArg norm (cov_cartesian hg hU x _ _)).trans_le ?_
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · have h₁ : fderiv ℝ (fun y => U y (tupleAxis K')) x (axis (K 0)) =
        (fderiv ℝ (slotArray U) x (axis (K 0))) K' := by
      have h₂ := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 → Fin 3 => V) K').hasFDerivAt.comp x
        (hU.slotArray.differentiable (by simp) x).hasFDerivAt).fderiv
      exact DFunLike.congr_fun h₂ (axis (K 0))
    rw [h₁]
    exact (PiLp.norm_apply_le _ K').trans (component_le (slotArray U) x (K 0))
  · rw [Fin.sum_univ_one]
    refine (congrArg norm (update_axes (U x) (tupleAxis K') 0 _)).trans_le ?_
    refine (norm_sum_le _ _).trans ?_
    have hs (p : Fin 3) : ‖christoffel (form g) x (axis (K 0)) (tupleAxis K' 0) p •
        U x (update (tupleAxis K') 0 (axis p))‖ ≤
          3 * ‖classicalGradient (matrix g) x‖ * ‖slotArray U x‖ := by
      rw [norm_smul]
      refine mul_le_mul (symbol_le hg h x (K 0) (K' 0) p) ?_ (norm_nonneg _) (by positivity)
      have he : (update (tupleAxis K') 0 (axis p) : Fin 1 → X) = tupleAxis fun _ => p := by
        funext j
        rw [Fin.fin_one_eq_zero j, update_self]
        rfl
      exact (congrArg (fun w : Fin 1 → X => ‖U x w‖) he).trans_le
        (PiLp.norm_apply_le (slotArray U x) fun _ => p)
    refine (Finset.sum_le_sum fun p _ => hs p).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

end Curvature.Coulomb.Canonical
