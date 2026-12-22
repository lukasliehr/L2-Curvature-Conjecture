import Mathlib.Algebra.Order.Chebyshev
import Curvature.TransportCap.Data
import Curvature.TransportCap.Expansion

/-!
# Lengths of spatial tensors

For the real geometric fields of Definition `st:fm139-1:transport-data`. At a point of the slab the
tensor length is the norm of a linear map to a Euclidean space. The spatial slots of a screen form
are its extension by zero on `N`, whose length is the square sum in a frame of the screen. Hence
`|χ|² = |χ̂|² + τ²/2`, and the trace is a spatial trace, which is Lipschitz with constant `√3`.
-/

open Filter Set Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.TransportCap

open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Observer (OrthoFrame)
open Chart (Form Lin)
open Tensor (ComplexTensor complexComponents complexMetricNorm)

section Length

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] {r s : ℕ}
    {D : NormalSlab J E M} {p : ℝ × M}

/-- The components of a complex tensor in a basis. -/
def arrayMap (b : Basis (Fin 3) ℝ E) (r s : ℕ) : ComplexTensor E r s →ₗ[ℝ] Array r s where
  toFun T := WithLp.toLp 2 (complexComponents b T)
  map_add' T T' := by
    ext I
    refine Complex.ext ?_ ?_
    · exact congrFun (map_add (Tensor.components b r s) T.1 T'.1) I
    · exact congrFun (map_add (Tensor.components b r s) T.2 T'.2) I
  map_smul' c T := by
    ext I
    refine Complex.ext ?_ ?_
    · refine (congrFun (map_smul (Tensor.components b r s) c T.1) I).trans ?_
      exact (Complex.smul_re c (complexComponents b T I)).symm
    · refine (congrFun (map_smul (Tensor.components b r s) c T.2) I).trans ?_
      exact (Complex.smul_im c (complexComponents b T I)).symm

theorem arrayMap_norm (hp : p.1 ∈ J.carrier) {c : Basis (Fin 3) ℝ E}
    (hc : OrthoFrame (D.slice p).toBilinForm c) (T : ComplexTensor E r s) :
    ‖arrayMap c r s T‖ = tensorLength D p T := by
  rw [tensorLength_eq hp,Tensor.complexMetricNorm_ortho (b := c) (L := lower D hp) hc,
    EuclideanSpace.norm_eq]
  rfl

variable (D p r s) in
/-- At every point the tensor length is the norm of a linear map. -/
theorem exists_arrayMap : ∃ L : ComplexTensor E r s →ₗ[ℝ] Array r s,
    ∀ T, ‖L T‖ = tensorLength D p T := by
  by_cases hp : p.1 ∈ J.carrier
  · obtain ⟨c,hc⟩ := exists_slice_frame D hp
    exact ⟨arrayMap c r s,arrayMap_norm hp hc⟩
  · exact ⟨0,fun T => by rw [tensorLength,dif_neg hp,LinearMap.zero_apply,norm_zero]⟩

theorem length_nonneg (T : ComplexTensor E r s) : 0 ≤ tensorLength D p T := by
  obtain ⟨L,hL⟩ := exists_arrayMap r s D p
  exact hL T ▸ norm_nonneg _

theorem length_add_le (T T' : ComplexTensor E r s) :
    tensorLength D p (T + T') ≤ tensorLength D p T + tensorLength D p T' := by
  obtain ⟨L,hL⟩ := exists_arrayMap r s D p
  rw [← hL,← hL,← hL,map_add]
  exact norm_add_le _ _

theorem length_sub_le (T T' : ComplexTensor E r s) :
    tensorLength D p (T - T') ≤ tensorLength D p T + tensorLength D p T' := by
  obtain ⟨L,hL⟩ := exists_arrayMap r s D p
  rw [← hL,← hL,← hL,map_sub]
  exact norm_sub_le _ _

theorem length_smul (c : ℝ) (T : ComplexTensor E r s) :
    tensorLength D p (c • T) = |c| * tensorLength D p T := by
  obtain ⟨L,hL⟩ := exists_arrayMap r s D p
  rw [← hL,← hL,map_smul,norm_smul,Real.norm_eq_abs]

theorem length_sub_abs (T T' : ComplexTensor E r s) :
    |tensorLength D p T - tensorLength D p T'| ≤ tensorLength D p (T - T') := by
  obtain ⟨L,hL⟩ := exists_arrayMap r s D p
  rw [← hL,← hL,← hL,map_sub]
  exact abs_norm_sub_norm_le _ _

end Length

section Forms

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O} {p : ℝ × M} {θ : A}

/-- The spatial slots of a spacetime form as a real spatial tensor. -/
def spatial (F : Form (ℝ × E)) : ComplexTensor E 0 2 :=
  (Tensor.ofBilinear (F.bilinearComp (.inr ℝ ℝ E) (.inr ℝ ℝ E)).toBilinForm,0)

theorem spatial_components (b : Basis (Fin 3) ℝ E) (F : Form (ℝ × E))
    (I : Tensor.Index (Fin 3) 0 2) :
    complexComponents b (spatial F) I = (F (0,b (I.2 0)) (0,b (I.2 1)) : ℂ) := by
  refine Complex.ext ?_ ?_
  · exact (Tensor.components_eq_evaluate b _ I.1 I.2).trans (Tensor.ofBilinear_apply _ _ _)
  · exact congrFun (map_zero (Tensor.components b 0 2)) I

theorem spatial_sub (F F' : Form (ℝ × E)) : spatial (F - F') = spatial F - spatial F' := by
  let b := finBasis ℝ E
  refine Prod.ext ((Tensor.components b 0 2).injective (funext fun I => ?_)) (sub_zero _).symm
  change _ = Tensor.components b 0 2 (_ - _) I
  rw [map_sub,Pi.sub_apply]
  simp only [spatial]
  rw [show I = (I.1,I.2) from rfl,Tensor.components_eq_evaluate,Tensor.components_eq_evaluate,
    Tensor.components_eq_evaluate,Tensor.ofBilinear_apply,Tensor.ofBilinear_apply,
    Tensor.ofBilinear_apply]
  rfl

theorem sum_index (f : Tensor.Index (Fin 3) 0 2 → ℝ) :
    ∑ I, f I = ∑ i, ∑ j, f (default,![i,j]) := by
  rw [Fintype.sum_prod_type,Fintype.sum_unique,← (finTwoArrowEquiv (Fin 3)).symm.sum_comp,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg f (Prod.ext (Subsingleton.elim _ _) rfl)

/-- The length of the spatial slots of a form is the square sum in every slice frame. -/
theorem spatial_length (hp : p.1 ∈ J.carrier) {c : Basis (Fin 3) ℝ E}
    (hc : OrthoFrame (D.slice p).toBilinForm c) (F : Form (ℝ × E)) :
    tensorLength D p (spatial F) ^ 2 = ∑ i, ∑ j, F (0,c i) (0,c j) ^ 2 := by
  have h0 : tensorLength D p (spatial F) = √(∑ I, ‖complexComponents c (spatial F) I‖ ^ 2) := by
    rw [tensorLength_eq hp]
    exact Tensor.complexMetricNorm_ortho (b := c) (L := lower D hp) hc _
  rw [h0,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),sum_index]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [spatial_components,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rfl

/-- The spatial trace of a form in a slice frame. The slot `T` does not contribute if the form
annihilates it. -/
theorem trace_slice (hp : p.1 ∈ J.carrier) {c : Basis (Fin 3) ℝ E}
    (hc : OrthoFrame (D.slice p).toBilinForm c) {F : Form (ℝ × E)} (hF : F (D.T p) = 0) :
    trace (D.metric p) F = ∑ i, F (0,c i) (0,c i) := by
  have hn := (D.positive p.1 hp p.2).ne'
  have hg (X Y : ℝ × E) : D.metric p X Y = D.metric p Y X := by
    rw [metric_slice D,metric_slice D,slice_symm D hp]
    ring
  have hi : (D.metric p).IsInvertible := Form.invertible_of_injective fun X Y h => by
    have h0 (Z : ℝ × E) : D.metric p (X - Y) Z = 0 := by rw [map_sub,h,sub_self,zero_apply]
    have h1 := h0 (1,0)
    have h2 := h0 (0,(X - Y).2)
    rw [metric_slice D] at h1 h2
    simp only [map_zero,mul_zero,add_zero,zero_add,mul_one] at h1 h2
    have h3 : (X - Y).1 = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp (neg_eq_zero.mp h)) hn
      · exact h
    have h4 : (X - Y).2 = 0 := by_contra fun h => (slice_pos D hp h).ne' h2
    exact sub_eq_zero.mp (Prod.ext h3 h4)
  let Q : (ℝ × E) →L[ℝ] ℝ × E := (ContinuousLinearMap.inr ℝ ℝ E).comp (.snd ℝ ℝ E)
  refine trace_eq (Q := Q) hi hg (fun X => ?_) fun X Y => ?_
  · have h (i) : D.metric p X (0,c i) = c.repr X.2 i := by
      rw [metric_slice D,mul_zero,zero_add]
      exact hc.coord X.2 i
    simp only [h]
    refine Prod.ext ?_ ?_
    · change (0:ℝ) = (∑ i, c.repr X.2 i • ((0:ℝ),c i)).1
      rw [Prod.fst_sum]
      simp
    · change X.2 = (∑ i, c.repr X.2 i • ((0:ℝ),c i)).2
      rw [Prod.snd_sum]
      exact (c.sum_repr X.2).symm
  · have h : X = Q X + (D.n p * X.1) • D.T p := by
      refine Prod.ext ?_ ?_
      · change X.1 = 0 + D.n p * X.1 * (D.n p)⁻¹
        field_simp
        ring
      · change X.2 = X.2 + (D.n p * X.1) • (0:E)
        rw [smul_zero,add_zero]
    conv_rhs => rw [h,map_add,map_smul,hF,smul_zero,add_zero]

/-- The trace is bounded by `√3` times the length of the spatial slots. -/
theorem trace_length (hp : p.1 ∈ J.carrier) {F : Form (ℝ × E)} (hF : F (D.T p) = 0) :
    |trace (D.metric p) F| ≤ √3 * tensorLength D p (spatial F) := by
  obtain ⟨c,hc⟩ := exists_slice_frame D hp
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg 3) (length_nonneg _))
  rw [mul_pow,Real.sq_sqrt (by norm_num),spatial_length hp hc,trace_slice hp hc hF]
  have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => F (0,c i) (0,c i))
  rw [Finset.card_univ,Fintype.card_fin] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num))
  exact Finset.single_le_sum (f := fun j => F (0,c i) (0,c j) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

section Screen

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A]

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
/-- A frame of the screen and the normal `N` give a frame of the slice. -/
theorem ScreenFrame.slice (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) {e : Fin 2 → ℝ × E}
    (he : ScreenFrame P p θ e) : ∃ c : Basis (Fin 3) ℝ E, OrthoFrame (D.slice p).toBilinForm c ∧
      ((0:ℝ),c 0) = P.N p θ ∧ ∀ B : Fin 2, ((0:ℝ),c B.succ) = e B := by
  have h1 (B) : e B = (0,(e B).2) :=
    Prod.ext ((mem_screen P hp hθ).mp (he.mem B)).1 rfl
  let v : Fin 3 → E := Fin.cons (Optical.PhaseSlab.normal P p θ) fun B => (e B).2
  have ho (i j) : D.slice p (v i) (v j) = if i = j then 1 else 0 := by
    refine Fin.cases ?_ (fun B => ?_) i <;> refine Fin.cases ?_ (fun C => ?_) j
    · exact (Optical.PhaseSlab.normal_unit P hp hθ).trans (if_pos rfl).symm
    · rw [if_neg (Fin.succ_ne_zero C).symm]
      refine (slice_symm D hp _ _).trans ?_
      exact (dx_ker P hp hθ _).mp ((mem_screen P hp hθ).mp (he.mem C)).2
    · rw [if_neg (Fin.succ_ne_zero B)]
      exact (dx_ker P hp hθ _).mp ((mem_screen P hp hθ).mp (he.mem B)).2
    · have h := he.ortho B C
      rw [h1 B,h1 C,metric_slice D,mul_zero,zero_add] at h
      simp only [Fin.succ_inj]
      exact h
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hz : D.slice p (∑ j, a j • v j) (v i) = a i := by
      rw [map_sum,sum_apply]
      simp only [map_smul,smul_apply,ho,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
        Finset.mem_univ,if_true]
    rw [ha,map_zero] at hz
    exact hz.symm
  let c := basisOfLinearIndependentOfCardEqFinrank hli (by rw [D.dimension,Fintype.card_fin])
  have hc (i) : c i = v i := by rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨c,fun i j => ?_,?_,fun B => ?_⟩
  · rw [hc,hc]
    exact ho i j
  · rw [hc]
    rfl
  · rw [hc,h1 B]
    rfl

/-- The length of the zero extension of a screen form. -/
theorem screen_length (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) {e : Fin 2 → ℝ × E}
    (he : ScreenFrame P p θ e) {F : Form (ℝ × E)} (hl : ∀ X Y, F (P.proj p θ X) Y = F X Y)
    (hr : ∀ X Y, F X (P.proj p θ Y) = F X Y) :
    tensorLength D p (spatial F) ^ 2 = ∑ B, ∑ C, F (e B) (e C) ^ 2 := by
  obtain ⟨c,hc,h0,h1⟩ := ScreenFrame.slice hp hθ he
  have hN : P.proj p θ (P.N p θ) = 0 := (P.laws hp hθ).proj_N
  have hl0 (Y : ℝ × E) : F (P.N p θ) Y = 0 := by rw [← hl,hN,map_zero,zero_apply]
  have hr0 (X : ℝ × E) : F X (P.N p θ) = 0 := by rw [← hr,hN,map_zero]
  rw [spatial_length hp hc]
  simp only [Fin.sum_univ_succ (n := 2),h0,h1,hl0,hr0]
  simp

end Screen

end Forms

end Curvature.TransportCap
