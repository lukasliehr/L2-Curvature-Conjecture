import Curvature.AngularCutoff.Rotation.Factor
import Curvature.AngularCutoff.Rotation.Frames
import Curvature.AngularCutoff.Rotation.Interpolation
import Curvature.Optical.InitialCap.Bridge

/-!
# Initial rotation in the spatial frame

Lemma `st:a16-alignment:rotation`. The oscillation bound compares a smooth
orthonormal frame with its value at the origin, whose polar factor is the
constant rotation. For the normals the difference `N₀ - aω` is small in
supremum and has a bounded round Hessian, so interpolation on the sphere
bounds its differential by `√η`. The unit length of the normals in the
metric and the limit of the metric at infinity are not used.
-/

open Filter MeasureTheory Set Module Manifold
open scoped ContDiff ENNReal Manifold Matrix RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

set_option maxSynthPendingDepth 3

namespace Curvature.AngularCutoff.Rotation

open Angular (Sphere Space planeAt identifyPlane)
open Dispersive (angularD)
open Initial (AngularChain.d AngularChain.H AngularChain.first_eq)
open Optical.InitialCap (angle_add angle_map inclusion_hessian)
open Optical.PhaseSlab (roundH roundH_apply angularD_radial)
open Optical.ScreenRules (columns frameArray frameArray_chart)
open Restart.Completed (sum_axis)
open Sobolev (axis norm_axis)

section Normals

variable {K η a : ℝ} {N : Sphere → Space}

/-- The differential of a map close to `±ω` with a bounded round Hessian. -/
theorem angular_close (hη : 0 ≤ η) (ha : |a| = 1)
    (hN : ContMDiff (𝓡 2) 𝓘(ℝ,Space) ∞ N) (h₀ : ∀ q, ‖N q - a • q.val‖ ≤ K * η)
    (h₂ : ∀ q, ‖roundH N q‖ ≤ K) (w : Sphere) (v : planeAt w) :
    ‖angularD N w v - a • v.val‖ ≤ (2 * K + (K + 1) / 2) * √η * ‖v‖ := by
  let L : Space →L[ℝ] Space := (-a) • ContinuousLinearMap.id ℝ Space
  let f (q : Sphere) : Space := N q + L q.val
  have hc : ContMDiff (𝓡 2) 𝓘(ℝ,Space) ∞ (fun q : Sphere => q.val) := contMDiff_coe_sphere
  have hL : ContMDiff (𝓡 2) 𝓘(ℝ,Space) ∞ (fun q : Sphere => L q.val) :=
    L.contDiff.contMDiff.comp hc
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ,Space) ∞ f := hN.add hL
  have hf₀ (q : Sphere) : f q = N q - a • q.val := by
    change N q + (-a) • q.val = _
    rw [neg_smul,sub_eq_add_neg]
  have hfd (q : Sphere) (v : planeAt q) : angularD f q v = angularD N q v - a • v.val := by
    obtain ⟨u,rfl⟩ := (identifyPlane q).surjective v
    have hi : AngularChain.d (fun q : Sphere => q.val) q (identifyPlane q u) =
      (identifyPlane q u).val := AngularChain.first_eq (hc q) u
    rw [angularD_radial (hf q),angularD_radial (hN q),(angle_add (hN q) (hL q) _ 0).1,
      (angle_map L (hc q) _ 0).1,hi]
    change _ + (-a) • ((identifyPlane q u).val : Space) = _
    rw [neg_smul,sub_eq_add_neg]
  have hfH (q : Sphere) (v : planeAt q) : ‖roundH f q v v‖ ≤ (K + 1) * ‖v‖ ^ 2 := by
    have he : roundH f q v v = roundH N q v v + (-a) • -(⟪v,v⟫ • q.val) := by
      rw [roundH_apply,roundH_apply,(angle_add (hN q) (hL q) v v).2,
        (angle_map L (hc q) v v).2,inclusion_hessian]
      rfl
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_neg,norm_neg,norm_smul,norm_eq_of_mem_sphere,Real.norm_eq_abs a,ha,
      real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _),one_mul,mul_one,add_mul,
      one_mul,sq]
    refine add_le_add_left (((roundH N q).le_opNorm₂ v v).trans ?_) _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (h₂ q) (by positivity)
  rw [← hfd]
  have hs (q : Sphere) : ‖f q‖ ≤ K * η := (congrArg norm (hf₀ q)).trans_le (h₀ q)
  have hf₂ : ContMDiff (𝓡 2) 𝓘(ℝ,Space) 2 f := hf.of_le two_le_smooth
  obtain rfl | hη' := hη.eq_or_lt
  · have hz : f ∘ Initial.Coercivity.radial = fun _ => 0 := funext fun x =>
      norm_le_zero_iff.mp ((hs _).trans_eq (mul_zero K))
    rw [differential_eq ((hf₂ w).of_le (by norm_num)),hz]
    simp
  · refine (sphere_interpolation hf₂ hs hfH (Real.sqrt_pos.mpr hη') w v).trans_eq ?_
    have h : η / √η = √η := Real.div_sqrt
    rw [show 2 * (K * η) / √η = 2 * K * (η / √η) by ring,h]
    ring

end Normals

section Rotation

variable {h : BilinearField 𝓘(ℝ,Space) Space} {E : Fin 3 → Space → Space} {K η : ℝ}

/-- The components of `Mᵀ g w` are the metric components in the frame. -/
theorem frame_components (hh : IsRiemannian 𝓘(ℝ,Space) h) (x w : Space) (i : Fin 3) :
    ((columns E x)ᵀ *ᵥ (CoordinateDensity.matrix (d := 3) h x *ᵥ w.ofLp)) i = h x w (E i x) := by
  let B := CoordinateDensity.form (d := 3) h x
  have hs : B w (E i x) = B (E i x) w :=
    (CoordinateDensity.metric_on (d := 3) hh).symm x (mem_univ x) w (E i x)
  refine Eq.trans ?_ hs.symm
  conv_rhs => rw [← sum_axis (E i x),← sum_axis w]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm)
  rw [Finset.sum_comm]
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,columns,Matrix.of_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [CoordinateDensity.matrix_apply]
  change _ = w b * (E i x a * h x (axis a) (axis b))
  simp only [axis]
  ring

/-- The constant of the rotation lemma. It depends only on `K`. -/
def rotationConstant (K : ℝ) : ℝ :=
  2 * (FrameChart.frameConstant K + K ^ 2 + K * (2 * K + (K + 1) / 2) + K ^ 2)

/-- A smooth orthonormal frame of a metric close to the identity is close to a constant rotation
`R`, and in this frame the angular differential of normals close to `aω` is close to `aRᵀ`. The
bounds in `L²` for an array and for its first derivatives are both implied by a bound of its `H¹`
norm. The rotation is chosen before the normals. -/
theorem initial_rotation (hh : IsRiemannian 𝓘(ℝ,Space) h) (hK : 1 ≤ K) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hlow : ∀ x v, K⁻¹ * ‖v‖ ^ 2 ≤ CoordinateDensity.form (d := 3) h x v v)
    (hup : ∀ x v, CoordinateDensity.form (d := 3) h x v v ≤ K * ‖v‖ ^ 2)
    (hE : ∀ i, ContDiff ℝ ∞ (E i))
    (ho : ∀ x i l, h x (E i x) (E l x) = if i = l then 1 else 0)
    (hI : ∀ x, √(∑ I : Fin 3 × Fin 3, (CoordinateDensity.form (d := 3) h x (axis I.1) (axis I.2) -
      if I.1 = I.2 then 1 else 0) ^ 2) ≤ K * η)
    (hg₀ : arrayL2 (FrameChart.metricD (CoordinateDensity.form (d := 3) h)) ≤
      ENNReal.ofReal (K * η))
    (hg₁ : arrayL2 (arrayD (FrameChart.metricD (CoordinateDensity.form (d := 3) h))) ≤
      ENNReal.ofReal (K * η))
    (hA₀ : ∀ m, arrayL2 (fun (I : Fin 3 × Fin 3) x => frameArray hh E m x I.1 I.2) ≤
      ENNReal.ofReal (K * η))
    (hA₁ : ∀ m, arrayL2 (arrayD fun (I : Fin 3 × Fin 3) x => frameArray hh E m x I.1 I.2) ≤
      ENNReal.ofReal (K * η)) :
    ∃ R ∈ Matrix.orthogonalGroup (Fin 3) ℝ, (∀ x, ‖columns E x - R‖ ≤ rotationConstant K * η) ∧
      ∀ a : ℝ, a = 1 ∨ a = -1 → ∀ N₀ : Space → Sphere → Space,
        (∀ x, ContMDiff (𝓡 2) 𝓘(ℝ,Space) ∞ (N₀ x)) →
        (∀ x w, ‖N₀ x w - a • w.val‖ ≤ K * η) → (∀ x w, ‖roundH (N₀ x) w‖ ≤ K) →
        a • Rᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ ∀ x w (v : planeAt w), ‖v‖ = 1 →
          ‖WithLp.toLp 2 ((columns E x)ᵀ *ᵥ (CoordinateDensity.matrix (d := 3) h x *ᵥ
            (angularD (N₀ x) w v).ofLp) - (a • Rᵀ) *ᵥ v.val.ofLp)‖ ≤ rotationConstant K * √η := by
  let g := CoordinateDensity.form (d := 3) h
  have hK₀ : 0 < K := one_pos.trans_le hK
  have H : FrameChart K g E :=
    ⟨hK,CoordinateDensity.metric_on (d := 3) hh,hlow,hup,hE,ho⟩
  simp only [frameArray_chart hh hE] at hA₀ hA₁
  have hosc := H.frame_oscillation hη₀ hg₀ hg₁ hA₀ hA₁
  have hF := FrameChart.frameConstant_nonneg hK₀.le
  obtain ⟨Q,hQ⟩ := polar_frame hK hη₀ (H.ortho 0) (H.norm_sq_le 0) fun v => by
    have h' := near_identity (hI 0) v v
    rwa [real_inner_self_eq_norm_sq,mul_assoc,← sq] at h'
  let C₁ := FrameChart.frameConstant K + K ^ 2
  have hC₁ : 0 ≤ C₁ := by positivity
  have hc (x : Space) (i : Fin 3) : ‖E i x - Q (axis i)‖ ≤ C₁ * η := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (E i 0) _).trans
      ((add_le_add (hosc i x 0) (hQ i)).trans_eq ?_)
    ring
  let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a i => Q (axis i) a
  have hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    refine (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr ?_
    ext i l
    have hi : ⟪Q (axis i),Q (axis l)⟫ = ⟪(axis i : Space),axis l⟫ := Q.inner_map_map _ _
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [Matrix.transpose_apply,R,Matrix.of_apply]
    rw [PiLp.inner_apply] at hi
    simp only [RCLike.inner_apply,conj_trivial,mul_comm (Q (axis l) _)] at hi
    rw [hi]
    simp [axis,EuclideanSpace.inner_single_left]
  refine ⟨R,hR,fun x => ?_,fun a ha N₀ hN hN₀ hN₂ => ?_⟩
  · have hn : ‖columns E x - R‖ ^ 2 = ∑ i, ‖E i x - Q (axis i)‖ ^ 2 := by
      rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity),
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Real.rpow_two,Real.norm_eq_abs,sq_abs]
      rfl
    refine le_trans (b := 2 * (C₁ * η)) ?_ ?_
    · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [hn]
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hc x i) 2).trans ?_
      rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      nlinarith [sq_nonneg (C₁ * η)]
    · rw [← mul_assoc,rotationConstant]
      refine mul_le_mul_of_nonneg_right ?_ hη₀
      have : 0 ≤ K * (2 * K + (K + 1) / 2) + K ^ 2 := by positivity
      simp only [C₁]
      linarith
  have ha₁ : |a| = 1 := by rcases ha with rfl | rfl <;> simp
  refine ⟨?_,fun x w v hv => ?_⟩
  · have hRR : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hR
    refine (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr ?_
    rw [Matrix.transpose_smul,Matrix.transpose_transpose,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,hRR]
    rcases ha with rfl | rfl <;> simp
  let W := angularD (N₀ x) w v
  have hsq : η ≤ √η := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]
    exact mul_le_of_le_one_right hη₀ hη₁
  let C₂ := C₁ + K * (2 * K + (K + 1) / 2) + K ^ 2
  have hC₂ : 0 ≤ C₂ := by positivity
  have hW : ‖W - a • v.val‖ ≤ (2 * K + (K + 1) / 2) * √η := by
    have h' := angular_close hη₀ ha₁ (hN x) (hN₀ x) (hN₂ x) w v
    rwa [hv,mul_one] at h'
  have hv' : ‖v.val‖ = 1 := hv
  have hi (i : Fin 3) : |h x W (E i x) - a * ⟪v.val,Q (axis i)⟫| ≤ C₂ * √η := by
    have he : h x W (E i x) - a * ⟪v.val,Q (axis i)⟫ = g x (W - a • v.val) (E i x) +
        a * (g x v.val (E i x) - ⟪v.val,E i x⟫) + a * ⟪v.val,E i x - Q (axis i)⟫ := by
      rw [map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,inner_sub_right,smul_eq_mul]
      change g x W (E i x) - _ = _
      ring
    have h₁ := (H.component_norm x (W - a • v.val) i).trans
      (mul_le_mul_of_nonneg_left hW hK₀.le)
    have h₂ : |g x v.val (E i x) - ⟪v.val,E i x⟫| ≤ K ^ 2 * √η := by
      refine (near_identity (hI x) v.val (E i x)).trans ?_
      rw [hv',mul_one]
      calc K * η * ‖E i x‖ ≤ K * √η * K := by
            gcongr
            exact H.frame_norm x i
        _ = _ := by ring
    have h₃ : |⟪v.val,E i x - Q (axis i)⟫| ≤ C₁ * √η := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hv',one_mul]
      exact (hc x i).trans (mul_le_mul_of_nonneg_left hsq hC₁)
    rw [he]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul,abs_mul,ha₁,one_mul,one_mul]
    refine (add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_
    simp only [C₂]
    ring
  have hO (i : Fin 3) : ((a • Rᵀ) *ᵥ v.val.ofLp) i = a * ⟪v.val,Q (axis i)⟫ := by
    rw [Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,PiLp.inner_apply]
    simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,R,Matrix.of_apply,
      RCLike.inner_apply,conj_trivial]
  refine le_trans (b := 2 * (C₂ * √η)) ?_ (le_of_eq ?_)
  · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    refine (Finset.sum_le_card_nsmul _ _ ((C₂ * √η) ^ 2) fun i _ => ?_).trans ?_
    · rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      change |((columns E x)ᵀ *ᵥ (CoordinateDensity.matrix (d := 3) h x *ᵥ W.ofLp)) i -
        ((a • Rᵀ) *ᵥ v.val.ofLp) i| ≤ _
      rw [frame_components hh,hO]
      exact hi i
    · rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      nlinarith [sq_nonneg (C₂ * √η)]
  · rw [← mul_assoc,rotationConstant]

end Rotation

end Curvature.AngularCutoff.Rotation
