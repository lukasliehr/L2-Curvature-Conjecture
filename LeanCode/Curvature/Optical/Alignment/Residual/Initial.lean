import Curvature.AngularCutoff.Rotation.Alignment
import Curvature.Optical.Alignment.ComponentBound

/-!
# The initial rotation in the common frame

The first step of Lemma `st:fd115-3:residual`. On one slice with `Λ⁻¹I ≤ g ≤ ΛI` one has
`dx ≤ Λ^{3/2}dμ_g`, and the Euclidean length of a differential is at most `√Λ` times its length in
the orthonormal frame. Hence the bounds of the connection array in `H¹(dμ_g)` give Cartesian bounds,
and the rotation lemma provides a constant matrix `O = aRᵀ` with
`|g(d_ωN[v],E_i) - (Ov)_i| ≤ C√η` at every point of the slice.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ContDiff ENNReal Manifold Matrix Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt)
open AngularCutoff.Rotation (arrayL2 arrayD rotationConstant initial_rotation frame_components)
open AngularCutoff.Rotation.FrameChart (metricD)
open Dispersive (angularD)
open Optical.ScreenRules (columns frameArray)
open Sobolev (axis)

/-- The Euclidean length of a covector is at most `√Λ` times its length in an orthonormal frame of
a form with `g ≤ ΛI`. -/
theorem covector_cartesian {g : Space →L[ℝ] Space →L[ℝ] ℝ} {E : Fin 3 → Space} {Λ : ℝ}
    (ho : ∀ i l, g (E i) (E l) = if i = l then 1 else 0) (hΛ : 0 ≤ Λ)
    (hg : ∀ w, g w w ≤ Λ * ‖w‖ ^ 2) (α : Space →L[ℝ] ℝ) :
    ∑ j, α (axis j) ^ 2 ≤ Λ * ∑ m, α (E m) ^ 2 := by
  let v : Space := ∑ j, α (axis j) • axis j
  have h₁ : α v = ∑ j, α (axis j) ^ 2 := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,sq]
  have h₂ : ‖v‖ ^ 2 = ∑ j, α (axis j) ^ 2 := by
    have hv (i : Fin 3) : v i = α (axis i) := by
      simp [v,Sobolev.axis,Pi.single_apply]
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [hv]
  have h₃ : α v = ∑ m, g v (E m) * α (E m) := by
    conv_lhs => rw [← expand_frame ho v,map_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [map_smul,smul_eq_mul]
  have h₄ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun m => g v (E m)) fun m => α (E m)
  rw [← h₃,parseval_frame ho,h₁] at h₄
  have h₅ : 0 ≤ ∑ m, α (E m) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₆ : 0 ≤ ∑ j, α (axis j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₇ := h₄.trans (mul_le_mul_of_nonneg_right ((hg v).trans_eq (by rw [h₂])) h₅)
  rcases h₆.eq_or_lt with h | h
  · rw [← h]
    positivity
  · refine le_of_mul_le_mul_right ?_ h
    calc _ = (∑ j, α (axis j) ^ 2) ^ 2 := (sq _).symm
      _ ≤ _ := h₇
      _ = _ := by ring

/-- The factor of the norm in `L²(dx)` against the norm in `L²(dμ_g)`. -/
def cartesianFactor (Λ : ℝ) : ℝ := (Λ ^ (((3:ℕ):ℝ)/2)) ^ ((2:ℝ≥0∞).toReal)⁻¹

/-- The enlarged constant K' of the initial bounds. -/
def initialSize (K Λ : ℝ) : ℝ := K + Λ + (1 + √Λ) * (cartesianFactor Λ * (2*K))

/-- The constant of the initial residual. -/
def initialCost (K Λ : ℝ) : ℝ := rotationConstant (initialSize K Λ)

theorem cartesianFactor_nonneg {Λ : ℝ} (hΛ : 1 ≤ Λ) : 0 ≤ cartesianFactor Λ :=
  Real.rpow_nonneg (Real.rpow_nonneg (zero_le_one.trans hΛ) _) _

section Slice
variable {K Λ η : ℝ} {h : BilinearField 𝓘(ℝ,Space) Space} (hh : IsRiemannian 𝓘(ℝ,Space) h)
  {E : Fin 3 → Space → Space}

/-- The array `(A_j)_{li}` of all connection coefficients of a frame of the slice. -/
def sliceArray (E : Fin 3 → Space → Space) (I : Fin 3 × Fin 3 × Fin 3) (x : Space) : ℝ :=
  frameArray hh E I.1 x I.2.1 I.2.2

/-- The comparison `dx ≤ Λ^{3/2}dμ_g` for norms. -/
theorem cartesian_norm (hΛ : 1 ≤ Λ) (hc : CoordinateDensity.Comparable (d := 3) h Λ)
    (f : Space → ℝ) : eLpNorm f 2 volume ≤ ENNReal.ofReal (cartesianFactor Λ) *
      eLpNorm f 2 (hh.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ)) := by
  have hv : hh.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ) =
      CoordinateDensity.measure (d := 3) h := CoordinateDensity.volume_eq (d := 3) hh
  rw [hv]
  exact CoordinateDensity.eLpNorm_le_of_measure_le
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hΛ) _)
      (CoordinateDensity.volume_le (d := 3) hh.symm hΛ hc) f 2

/-- The Cartesian derivatives of the arrays with a fixed direction. -/
theorem array_cartesian (hΛ : 1 ≤ Λ) (hc : CoordinateDensity.Comparable (d := 3) h Λ)
    (ho : ∀ x i l, h x (E i x) (E l x) = if i = l then 1 else 0) (m : Fin 3) (x : Space) :
    √(∑ J : Fin 3 × Fin 3 × Fin 3,
      arrayD (fun (I : Fin 3 × Fin 3) x => frameArray hh E m x I.1 I.2) J x ^ 2) ≤
      √Λ * √(∑ J : Fin 3 × (Fin 3 × Fin 3 × Fin 3),
        fderiv ℝ (sliceArray hh E J.2) x (E J.1 x) ^ 2) := by
  have hΛ₀ := zero_le_one.trans hΛ
  rw [← Real.sqrt_mul hΛ₀]
  refine Real.sqrt_le_sqrt ?_
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine (Finset.sum_le_sum fun I _ => covector_cartesian (g := h x) (ho x) hΛ₀
    (fun w => (hc x w).2) (fderiv ℝ (sliceArray hh E (m,I)) x)).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hΛ₀
  rw [Finset.sum_comm,Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Fintype.sum_prod_type (f := fun J : Fin 3 × Fin 3 × Fin 3 =>
    fderiv ℝ (sliceArray hh E J) x (E j x) ^ 2)]
  exact Finset.single_le_sum (f := fun r => ∑ I : Fin 3 × Fin 3,
    fderiv ℝ (sliceArray hh E (r,I)) x (E j x) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ m)

/-- **The initial rotation.** The matrix R is chosen before the normals. -/
theorem slice_rotation (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) (hη : η ∈ Icc (0:ℝ) 1)
    (hc : CoordinateDensity.Comparable (d := 3) h Λ) (hE : ∀ i, ContDiff ℝ ∞ (E i))
    (ho : ∀ x i l, h x (E i x) (E l x) = if i = l then 1 else 0)
    (hm : (⨆ x, ENNReal.ofReal (√(∑ I : Fin 3 × Fin 3, (h x (axis I.1) (axis I.2) -
        if I.1 = I.2 then 1 else 0) ^ 2))) +
      (arrayL2 (metricD (CoordinateDensity.form (d := 3) h)) +
        arrayL2 (arrayD (metricD (CoordinateDensity.form (d := 3) h)))) ≤ ENNReal.ofReal (K*η))
    (hA : eLpNorm (fun x => √(∑ I, sliceArray hh E I x ^ 2)) 2
        (hh.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ)) +
      eLpNorm (fun x => √(∑ J : Fin 3 × (Fin 3 × Fin 3 × Fin 3),
        fderiv ℝ (sliceArray hh E J.2) x (E J.1 x) ^ 2)) 2
        (hh.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ)) ≤ ENNReal.ofReal (2*K*η)) :
    ∃ R ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∀ a : ℝ, a = 1 ∨ a = -1 →
      ∀ N₀ : Space → Sphere → Space, (∀ x, ContMDiff (𝓡 2) 𝓘(ℝ,Space) ∞ (N₀ x)) →
        (∀ x w, ‖N₀ x w - a • w.val‖ ≤ K * η) →
        (∀ x w, ‖PhaseSlab.roundH (N₀ x) w‖ ≤ K) →
        a • Rᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
          ∀ x w (v : planeAt w), ‖v‖ = 1 → ∀ i,
            |h x (angularD (N₀ x) w v) (E i x) - ((a • Rᵀ) *ᵥ v.val.ofLp) i| ≤
              initialCost K Λ * √η := by
  have hK₀ := zero_lt_one.trans_le hK
  have hΛ₀ := zero_lt_one.trans_le hΛ
  have hC := cartesianFactor_nonneg hΛ
  have hs := Real.sqrt_nonneg Λ
  let k := initialSize K Λ
  have h₁ : K ≤ k := by
    have : 0 ≤ (1 + √Λ) * (cartesianFactor Λ * (2*K)) := by positivity
    change K ≤ K + Λ + _
    linarith
  have h₂ : Λ ≤ k := by
    have : 0 ≤ (1 + √Λ) * (cartesianFactor Λ * (2*K)) := by positivity
    change Λ ≤ K + Λ + _
    linarith
  have h₃ : cartesianFactor Λ * (2*K) ≤ k := by
    have h : cartesianFactor Λ * (2*K) ≤ (1 + √Λ) * (cartesianFactor Λ * (2*K)) :=
      le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hs)
    change _ ≤ K + Λ + _
    linarith
  have h₄ : √Λ * (cartesianFactor Λ * (2*K)) ≤ k := by
    have h : √Λ * (cartesianFactor Λ * (2*K)) ≤ (1 + √Λ) * (cartesianFactor Λ * (2*K)) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
    change _ ≤ K + Λ + _
    linarith
  have hk : 1 ≤ k := hK.trans h₁
  have hle {b : ℝ} (hb : b ≤ k) : b * η ≤ k * η := mul_le_mul_of_nonneg_right hb hη.1
  have hA₁ := le_self_add.trans hA
  have hA₂ := le_add_self.trans hA
  have hg := (le_add_self.trans hm).trans (ENNReal.ofReal_le_ofReal (hle h₁))
  have hf {b : ℝ} (hb : 0 ≤ b) : ENNReal.ofReal b * ENNReal.ofReal (2*K*η) =
      ENNReal.ofReal (b * (2*K) * η) := by
    rw [← ENNReal.ofReal_mul hb]
    congr 1
    ring
  obtain ⟨R,hR,-,H⟩ := initial_rotation hh hk hη.1 hη.2
    (fun x v => (mul_le_mul_of_nonneg_right (inv_anti₀ hΛ₀ h₂) (sq_nonneg _)).trans (hc x v).1)
    (fun x v => (hc x v).2.trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))) hE ho
    (fun x => ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK₀.le hη.1)).mp
      ((le_iSup (fun x => ENNReal.ofReal (√(∑ I : Fin 3 × Fin 3, (h x (axis I.1) (axis I.2) -
        if I.1 = I.2 then 1 else 0) ^ 2))) x).trans (le_self_add.trans hm))).trans (hle h₁))
    (le_self_add.trans hg) (le_add_self.trans hg)
    (fun m => by
      refine (eLpNorm_mono_real (g := fun x => √(∑ I, sliceArray hh E I x ^ 2)) fun x => ?_).trans
        ((cartesian_norm hh hΛ hc _).trans ((mul_le_mul_right hA₁ _).trans ((hf hC).trans_le
          (ENNReal.ofReal_le_ofReal (hle h₃)))))
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      rw [Fintype.sum_prod_type (f := fun I : Fin 3 × Fin 3 × Fin 3 => sliceArray hh E I x ^ 2)]
      exact Finset.single_le_sum (f := fun r => ∑ I : Fin 3 × Fin 3, sliceArray hh E (r,I) x ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ m))
    (fun m => by
      refine (eLpNorm_mono_real (g := fun x => √Λ * √(∑ J : Fin 3 × (Fin 3 × Fin 3 × Fin 3),
        fderiv ℝ (sliceArray hh E J.2) x (E J.1 x) ^ 2)) fun x => ?_).trans
          ((eLpNorm_const_smul_le (c := √Λ)).trans ?_)
      · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact array_cartesian hh hΛ hc ho m x
      · rw [Real.enorm_of_nonneg hs]
        refine (mul_le_mul_right ((cartesian_norm hh hΛ hc _).trans ((mul_le_mul_right hA₂ _).trans
          (hf hC).le)) _).trans ?_
        rw [← ENNReal.ofReal_mul hs]
        refine ENNReal.ofReal_le_ofReal ((le_of_eq ?_).trans (hle h₄))
        ring)
  refine ⟨R,hR,fun a ha N₀ hN h₀ h₅ => ?_⟩
  obtain ⟨hO,hb⟩ := H a ha N₀ hN (fun x w => (h₀ x w).trans (hle h₁))
    fun x w => (h₅ x w).trans h₁
  refine ⟨hO,fun x w v hv i => ?_⟩
  refine le_trans (le_of_eq ?_) ((PiLp.norm_apply_le _ i).trans (hb x w v hv))
  rw [Real.norm_eq_abs]
  exact congrArg (fun r : ℝ => |r - ((a • Rᵀ) *ᵥ v.val.ofLp) i|)
    (frame_components hh x (angularD (N₀ x) w v) i).symm

end Slice
end Curvature.Optical.Alignment
