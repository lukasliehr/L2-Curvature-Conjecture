import Curvature.Heat.SymbolCalculus

/-!
# Complexification of a real closed form

Item (2) of `st:low-reference:time-window:background`. The pairs `x+iy` over a real Hilbert space
form a complex Hilbert space with the conjugation `x-iy`. A dense contractive inclusion `V → H` of
real Hilbert spaces, that is, a closed nonnegative real form with `q(v,v)=‖v‖²-‖iv‖²`, extends to
a closed form of the pairs which commutes with the conjugations. Its resolvent and its continuous
calculus therefore restrict to the real space.
-/

open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Curvature.LowReference

/-- The pairs `x+iy` over a real space. -/
def Pairs (H : Type*) := H × H

namespace Pairs

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]

/-- The pair `x+iy`. -/
def mk (x y : H) : Pairs H := (x,y)

instance : AddCommGroup (Pairs H) := inferInstanceAs (AddCommGroup (H × H))

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
theorem ext_pair {z w : Pairs H} (h₁ : z.1 = w.1) (h₂ : z.2 = w.2) : z = w := Prod.ext h₁ h₂

instance : Module ℂ (Pairs H) where
  smul c z := (c.re • z.1 - c.im • z.2,c.re • z.2 + c.im • z.1)
  one_smul z := ext_pair (show (1:ℝ) • z.1 - (0:ℝ) • z.2 = z.1 by module)
    (show (1:ℝ) • z.2 + (0:ℝ) • z.1 = z.2 by module)
  mul_smul a b z := by
    refine ext_pair ?_ ?_
    · change (a * b).re • z.1 - (a * b).im • z.2 =
        a.re • (b.re • z.1 - b.im • z.2) - a.im • (b.re • z.2 + b.im • z.1)
      rw [Complex.mul_re,Complex.mul_im]
      module
    · change (a * b).re • z.2 + (a * b).im • z.1 =
        a.re • (b.re • z.2 + b.im • z.1) + a.im • (b.re • z.1 - b.im • z.2)
      rw [Complex.mul_re,Complex.mul_im]
      module
  smul_zero a := ext_pair (show a.re • (0:H) - a.im • (0:H) = 0 by simp)
    (show a.re • (0:H) + a.im • (0:H) = 0 by simp)
  smul_add a z w := ext_pair
    (show a.re • (z.1 + w.1) - a.im • (z.2 + w.2) =
      a.re • z.1 - a.im • z.2 + (a.re • w.1 - a.im • w.2) by module)
    (show a.re • (z.2 + w.2) + a.im • (z.1 + w.1) =
      a.re • z.2 + a.im • z.1 + (a.re • w.2 + a.im • w.1) by module)
  add_smul a b z := ext_pair
    (show (a.re + b.re) • z.1 - (a.im + b.im) • z.2 =
      a.re • z.1 - a.im • z.2 + (b.re • z.1 - b.im • z.2) by module)
    (show (a.re + b.re) • z.2 + (a.im + b.im) • z.1 =
      a.re • z.2 + a.im • z.1 + (b.re • z.2 + b.im • z.1) by module)
  zero_smul z := ext_pair (show (0:ℝ) • z.1 - (0:ℝ) • z.2 = 0 by simp)
    (show (0:ℝ) • z.2 + (0:ℝ) • z.1 = 0 by simp)

theorem smul_eq (c : ℂ) (z : Pairs H) :
    c • z = mk (c.re • z.1 - c.im • z.2) (c.re • z.2 + c.im • z.1) := rfl

/-- The Hermitian extension of the real inner product, conjugate linear on the left. -/
@[reducible] def core : InnerProductSpace.Core ℂ (Pairs H) where
  inner z w := ⟨⟪z.1,w.1⟫_ℝ + ⟪z.2,w.2⟫_ℝ,⟪z.1,w.2⟫_ℝ - ⟪z.2,w.1⟫_ℝ⟩
  conj_inner_symm z w := by
    refine Complex.ext ?_ ?_
    · change ⟪w.1,z.1⟫_ℝ + ⟪w.2,z.2⟫_ℝ = ⟪z.1,w.1⟫_ℝ + ⟪z.2,w.2⟫_ℝ
      rw [real_inner_comm,real_inner_comm z.2]
    · change -(⟪w.1,z.2⟫_ℝ - ⟪w.2,z.1⟫_ℝ) = ⟪z.1,w.2⟫_ℝ - ⟪z.2,w.1⟫_ℝ
      rw [real_inner_comm,real_inner_comm z.1]
      ring
  re_inner_nonneg z := add_nonneg real_inner_self_nonneg real_inner_self_nonneg
  add_left z w u := by
    refine Complex.ext ?_ ?_
    · change ⟪z.1 + w.1,u.1⟫_ℝ + ⟪z.2 + w.2,u.2⟫_ℝ =
        ⟪z.1,u.1⟫_ℝ + ⟪z.2,u.2⟫_ℝ + (⟪w.1,u.1⟫_ℝ + ⟪w.2,u.2⟫_ℝ)
      rw [inner_add_left,inner_add_left]
      ring
    · change ⟪z.1 + w.1,u.2⟫_ℝ - ⟪z.2 + w.2,u.1⟫_ℝ =
        ⟪z.1,u.2⟫_ℝ - ⟪z.2,u.1⟫_ℝ + (⟪w.1,u.2⟫_ℝ - ⟪w.2,u.1⟫_ℝ)
      rw [inner_add_left,inner_add_left]
      ring
  smul_left z w c := by
    refine Complex.ext ?_ ?_
    · change ⟪c.re • z.1 - c.im • z.2,w.1⟫_ℝ + ⟪c.re • z.2 + c.im • z.1,w.2⟫_ℝ =
        c.re * (⟪z.1,w.1⟫_ℝ + ⟪z.2,w.2⟫_ℝ) - -c.im * (⟪z.1,w.2⟫_ℝ - ⟪z.2,w.1⟫_ℝ)
      rw [inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
        real_inner_smul_left,real_inner_smul_left]
      ring
    · change ⟪c.re • z.1 - c.im • z.2,w.2⟫_ℝ - ⟪c.re • z.2 + c.im • z.1,w.1⟫_ℝ =
        c.re * (⟪z.1,w.2⟫_ℝ - ⟪z.2,w.1⟫_ℝ) + -c.im * (⟪z.1,w.1⟫_ℝ + ⟪z.2,w.2⟫_ℝ)
      rw [inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
        real_inner_smul_left,real_inner_smul_left]
      ring
  definite z h := by
    have he : ⟪z.1,z.1⟫_ℝ + ⟪z.2,z.2⟫_ℝ = 0 := congrArg Complex.re h
    have h₁ := real_inner_self_nonneg (x := z.1)
    have h₂ := real_inner_self_nonneg (x := z.2)
    exact ext_pair (inner_self_eq_zero (𝕜 := ℝ).mp (by linarith))
      (inner_self_eq_zero (𝕜 := ℝ).mp (by linarith))

instance : NormedAddCommGroup (Pairs H) := core.toNormedAddCommGroup

instance : InnerProductSpace ℂ (Pairs H) := InnerProductSpace.ofCore _

theorem inner_eq (z w : Pairs H) :
    ⟪z,w⟫_ℂ = ⟨⟪z.1,w.1⟫_ℝ + ⟪z.2,w.2⟫_ℝ,⟪z.1,w.2⟫_ℝ - ⟪z.2,w.1⟫_ℝ⟩ := rfl

theorem norm_sq (z : Pairs H) : ‖z‖ ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  have h : (⟪z,z⟫_ℂ).re = ‖z‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) z
  rw [← h,← real_inner_self_eq_norm_sq z.1,← real_inner_self_eq_norm_sq z.2]
  rfl

/-- The pairs with the Hilbert norm of the product. -/
def isometry : Pairs H ≃ᵢ WithLp 2 (H × H) where
  toFun z := WithLp.toLp 2 (z.1,z.2)
  invFun w := mk w.fst w.snd
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun z w => by
    rw [dist_eq_norm,dist_eq_norm]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq,WithLp.prod_norm_sq_eq_of_L2]
    rfl

instance [CompleteSpace H] : CompleteSpace (Pairs H) := isometry.completeSpace_iff.mpr inferInstance

theorem continuous_mk : Continuous fun p : H × H => mk p.1 p.2 :=
  isometry.symm.continuous.comp (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.continuous

/-- The conjugation `x+iy ↦ x-iy`. -/
def reflection : Heat.Conjugation (Pairs H) where
  J :=
    { toFun := fun z => mk z.1 (-z.2)
      map_add' := fun z w => ext_pair rfl (neg_add z.2 w.2)
      map_smul' := fun r z => ext_pair
        (show r • z.1 - (0:ℝ) • z.2 = r • z.1 - (0:ℝ) • -z.2 by simp)
        (show -(r • z.2 + (0:ℝ) • z.1) = r • -z.2 + (0:ℝ) • z.1 by simp)
      norm_map' := fun z => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        rw [norm_sq,norm_sq]
        change ‖z.1‖ ^ 2 + ‖-z.2‖ ^ 2 = _
        rw [norm_neg]) }
  involutive z := ext_pair rfl (neg_neg z.2)
  inner z w := by
    refine Complex.ext ?_ ?_
    · change ⟪z.1,w.1⟫_ℝ + ⟪-z.2,-w.2⟫_ℝ = ⟪z.1,w.1⟫_ℝ + ⟪z.2,w.2⟫_ℝ
      rw [inner_neg_neg]
    · change ⟪z.1,-w.2⟫_ℝ - ⟪-z.2,w.1⟫_ℝ = -(⟪z.1,w.2⟫_ℝ - ⟪z.2,w.1⟫_ℝ)
      rw [inner_neg_left,inner_neg_right]
      ring

theorem mem_fixed_iff (z : Pairs H) : z ∈ (reflection (H := H)).fixed ↔ z.2 = 0 := by
  rw [Heat.Conjugation.mem_fixed]
  refine ⟨fun h => ?_,fun h => ext_pair rfl ?_⟩
  · have he : -z.2 = z.2 := congrArg Prod.snd h
    have h₂ : (2:ℝ) • z.2 = 0 := by
      rw [two_smul]
      exact (congrArg (· + z.2) he).symm.trans (neg_add_cancel z.2)
    exact (smul_eq_zero.mp h₂).resolve_left two_ne_zero
  · change -z.2 = z.2
    rw [h,neg_zero]

/-- The real space is the fixed space of the conjugation. -/
def fixedEquiv : H ≃ₗᵢ[ℝ] (reflection (H := H)).fixed where
  toFun x := ⟨mk x 0,(mem_fixed_iff _).mpr rfl⟩
  map_add' x y := Subtype.ext (ext_pair rfl (add_zero (0:H)).symm)
  map_smul' r x := Subtype.ext (ext_pair (show r • x = r • x - (0:ℝ) • (0:H) by simp)
    (show (0:H) = r • (0:H) + (0:ℝ) • x by simp))
  invFun z := z.val.1
  left_inv _ := rfl
  right_inv z := Subtype.ext (ext_pair rfl ((mem_fixed_iff _).mp z.property).symm)
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    change ‖mk x 0‖ ^ 2 = _
    rw [norm_sq]
    change ‖x‖ ^ 2 + ‖(0:H)‖ ^ 2 = _
    rw [norm_zero]
    ring)

theorem fixedEquiv_val (x : H) : (fixedEquiv x : Pairs H) = mk x 0 := rfl

end Pairs

open Pairs

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (i : V →L[ℝ] H) (hi : Function.Injective i) (hd : DenseRange i) (hn : ∀ v, ‖i v‖ ≤ ‖v‖)

/-- The closed form of the pairs over a real closed form. -/
def complexForm : Heat.ClosedForm (Pairs H) (Pairs V) where
  iota := LinearMap.mkContinuous
    { toFun := fun z => mk (i z.1) (i z.2)
      map_add' := fun z w => ext_pair (map_add i z.1 w.1) (map_add i z.2 w.2)
      map_smul' := fun c z => ext_pair
        (show i (c.re • z.1 - c.im • z.2) = c.re • i z.1 - c.im • i z.2 by
          rw [map_sub,map_smul,map_smul])
        (show i (c.re • z.2 + c.im • z.1) = c.re • i z.2 + c.im • i z.1 by
          rw [map_add,map_smul,map_smul]) } 1 fun z => by
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_sq,norm_sq]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hn z.1) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hn z.2) 2)
  injective z w h := ext_pair (hi (congrArg Prod.fst h)) (hi (congrArg Prod.snd h))
  dense := by
    have hs : Function.Surjective fun p : H × H => mk p.1 p.2 := fun z => ⟨(z.1,z.2),rfl⟩
    refine (hs.denseRange.comp (hd.prodMap hd) continuous_mk).mono ?_
    rintro _ ⟨p,rfl⟩
    exact ⟨mk p.1 p.2,rfl⟩
  norm_le z := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq,norm_sq]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hn z.1) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hn z.2) 2)

theorem complexForm_iota (z : Pairs V) :
    (complexForm i hi hd hn).iota z = mk (i z.1) (i z.2) := rfl

/-- The conjugations of the pairs commute with the inclusion of the form domain. -/
def complexConjugation : (complexForm i hi hd hn).Conjugation where
  ambient := reflection
  form := reflection
  commutes z := ext_pair rfl (map_neg i z.2).symm

theorem complexConjugation_iota (v : V) :
    (complexConjugation i hi hd hn).iota (fixedEquiv v) = fixedEquiv (i v) :=
  Subtype.ext (ext_pair rfl (map_zero i))

/-- The real resolvent `R`, characterized by `⟪Rh,v⟫+q(Rh,v)=⟪h,v⟫`. -/
theorem complexConjugation_resolvent (h : H) :
    (complexConjugation i hi hd hn).resolvent (fixedEquiv h) = fixedEquiv (i (i.adjoint h)) := by
  refine Subtype.ext ?_
  have he : (complexForm i hi hd hn).resolventV (mk h 0) = mk (i.adjoint h) 0 := by
    refine ext_inner_left ℂ fun v => ?_
    rw [Heat.ClosedForm.inner_resolventV,inner_eq,inner_eq]
    refine Complex.ext ?_ ?_
    · change ⟪i v.1,h⟫_ℝ + ⟪i v.2,(0:H)⟫_ℝ = ⟪v.1,i.adjoint h⟫_ℝ + ⟪v.2,(0:V)⟫_ℝ
      rw [ContinuousLinearMap.adjoint_inner_right,inner_zero_right,inner_zero_right]
    · change ⟪i v.1,(0:H)⟫_ℝ - ⟪i v.2,h⟫_ℝ = ⟪v.1,(0:V)⟫_ℝ - ⟪v.2,i.adjoint h⟫_ℝ
      rw [ContinuousLinearMap.adjoint_inner_right,inner_zero_right,inner_zero_right]
  change (complexForm i hi hd hn).resolvent (mk h 0) = mk (i (i.adjoint h)) 0
  rw [Heat.ClosedForm.resolvent_apply,he]
  exact ext_pair rfl (map_zero i)

include hi hd hn in
/-- Item (2) for real forms. There is a unital calculus of the real continuous functions on `[0,1]`
in the bounded operators of the real space, with the uniform norm on the functions. It sends the
coordinate to the resolvent `R = i i†` and agrees with the calculus of the complexification. -/
theorem real_form : ∃ Φ : Heat.Symbol →ₐ[ℝ] (H →L[ℝ] H),
    (∀ g x, mk (Φ g x) 0 = (complexForm i hi hd hn).op g (mk x 0)) ∧
    Φ Heat.coord = i.comp i.adjoint ∧ Continuous Φ ∧ (∀ g, ‖Φ g‖ ≤ ‖g‖) ∧
    (∀ g, IsSelfAdjoint (Φ g)) ∧ (∀ g, 0 ≤ g → ∀ x, 0 ≤ ⟪x,Φ g x⟫_ℝ) ∧
    ‖i.comp i.adjoint‖ ≤ 1 ∧ (∀ h v, ⟪i.adjoint h,v⟫_ℝ = ⟪h,i v⟫_ℝ) := by
  let A := complexConjugation i hi hd hn
  let e : H ≃ₗᵢ[ℝ] A.ambient.fixed := fixedEquiv
  let Φ : Heat.Symbol →ₐ[ℝ] (H →L[ℝ] H) :=
    ((e.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv : _ ≃A[ℝ] _) : _ →ₐ[ℝ] _).comp A.op
  have hΦ (g : Heat.Symbol) (x : H) : Φ g x = e.symm (A.op g (e x)) := rfl
  have hm (g : Heat.Symbol) (x : H) : e (Φ g x) = A.op g (e x) := by
    rw [hΦ,e.apply_symm_apply]
  have hb (g : Heat.Symbol) : ‖Φ g‖ ≤ ‖g‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun x => ?_
    rw [hΦ,e.symm.norm_map]
    exact ((A.op g).le_opNorm _).trans (by
      rw [e.norm_map]
      exact mul_le_mul_of_nonneg_right (A.norm_op_le g) (norm_nonneg x))
  have hc : Φ Heat.coord = i.comp i.adjoint := by
    refine ContinuousLinearMap.ext fun x => e.injective ?_
    rw [hm,A.op_coord]
    exact complexConjugation_resolvent i hi hd hn x
  refine ⟨Φ,fun g x => congrArg Subtype.val (hm g x),hc,?_,hb,fun g => ?_,fun g hg x => ?_,?_,
    fun h v => ContinuousLinearMap.adjoint_inner_left i v h⟩
  · exact AddMonoidHomClass.continuous_of_bound Φ 1 fun g => (hb g).trans_eq (one_mul _).symm
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪Φ g x,y⟫_ℝ = ⟪x,Φ g y⟫_ℝ
    rw [← e.inner_map_map,← e.inner_map_map x,hm,hm]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (A.op_selfAdjoint g)) _ _
  · rw [← e.inner_map_map,hm]
    exact A.op_nonneg hg _
  · rw [← hc]
    refine (hb _).trans ((ContinuousMap.norm_le _ zero_le_one).mpr fun r => ?_)
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨by linarith [r.property.1,show Heat.coord r = r.val from rfl],r.property.2⟩

end Curvature.LowReference
