import Curvature.Initial.TensorLeaf.Connection

/-!
# Area pivots, graph energies and operator domains

The last covariant slots use the orthonormal frame. As in the
plane connection calculus, the new first slot is a coordinate
covector, with inverse metric in its scalar product.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace
noncomputable section

namespace Curvature.Initial.TensorLeaf
open Heat.Plane (X Comparable BundleData)
open Sharp.Frame (ListSpace Word basis)
attribute [local instance] InnerProductSpace.complexToReal

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 320000

variable {c : ℝ} (P : Comparable c) (m : ℕ)

private abbrev Arr (m : ℕ) := ((Fin 0 → Fin 2) × Word m) → ℝ

private def split : Arr (m+1) ≃ₗ[ℝ] (Fin 2 → Arr m) where
  toFun f i ij := f (ij.1,Fin.cons i ij.2)
  invFun u ij := u (ij.2 0) (ij.1,Fin.tail ij.2)
  left_inv f := by
    funext ⟨I,J⟩
    simp only [Fin.cons_self_tail]
  right_inv u := by
    funext i ⟨I,J⟩
    simp only [Fin.cons_zero,Fin.tail_cons]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Insert a chart basis vector in the first covariant slot.
The remaining entries use the orthonormal frame. -/
def rows (x : X) : Tensor X 0 (m+1) ≃ₗ[ℝ] (Fin 2 → ListSpace m) :=
  ((Tensor.components basis _ _).trans (split m)).trans
    (LinearEquiv.piCongrRight fun _ =>
      (Tensor.components basis 0 m).symm.trans (entries P x m))

/-- The induced Levi-Civita connection on all the covariant slots. -/
theorem derivative_entry (f : X → ListSpace m) (x v : X) (w : Word m) :
    (show ListSpace m from (bundle P m).D f x v) w = fderiv ℝ f x v w -
      ∑ a, ∑ i, omega P x v i (w a) * f x (Function.update w a i) := by
  change derivative P f x v w = _
  rw [derivative_apply,PiLp.sub_apply,correction,Sharp.Frame.Slot.action_apply]

theorem scalar (f : X → ListSpace 0) (x v : X) :
    (bundle P 0).D f x v = fderiv ℝ f x v := by
  change derivative P f x v = _
  apply PiLp.ext
  intro w
  simp [derivative_apply,correction,Sharp.Frame.Slot.action_apply]

abbrev Classes (p : ℝ≥0∞) := Lp (bundle P m).ModelC p P.μ
abbrev RealClasses (p : ℝ≥0∞) [Fact (1 ≤ p)] := (bundle P m).realLp P p
abbrev H := (bundle P m).H P
abbrev Hnext := (bundle P m).G P
abbrev V := (bundle P m).testGraph P |>.Domain
abbrev F := (bundle P m).closedForm P
abbrev realF := (bundle P m).realForm P

theorem norm_class (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : Classes P m p) :
    ‖u‖ = (eLpNorm (fun x => ‖(bundle P m).coords.representative u x‖) p P.μ).toReal :=
  (bundle P m).norm_section_class P u

theorem pairing (u v : H P m) :
    ⟪v,u⟫_ℂ = ∫ x, ⟪(bundle P m).coords.representative v x,
      (bundle P m).coords.representative u x⟫_ℂ ∂P.μ := by
  let B := bundle P m
  have hh := (B.coords.pairing (B.coords.mem_representative u)
    (B.coords.mem_representative v)).2
  simpa only [B.coords.classOf_representative,B.encode,LinearIsometryEquiv.inner_map_map] using! hh

abbrev gradient : V P m →L[ℂ] Hnext P m := (bundle P m).testGraph P |>.gradient

theorem energy (u v : V P m) :
    (F P m).q u v = ⟪gradient P m v,gradient P m u⟫_ℂ :=
  (bundle P m).closedForm_energy P u v

theorem real_energy (u v : (realF P m).form.fixed) :
    ((realF P m).realEnergy u v : ℂ) = ⟪gradient P m v.val,gradient P m u.val⟫_ℂ :=
  ((realF P m).realEnergy_coe u v).trans (energy P m _ _)

theorem graph_norm (u : V P m) :
    ‖u‖ ^ 2 = ‖(F P m).iota u‖ ^ 2 + ‖gradient P m u‖ ^ 2 :=
  (bundle P m).form_projections P |>.2.2.2 u

theorem complex_domain :
    (F P m).generator.domain = (F P m).resolvent.range ∧
    IsSelfAdjoint (F P m).generator ∧
    ∀ u : (F P m).generator.domain,
      (F P m).resolvent (u.val + (F P m).generator u) = u.val :=
  ⟨rfl,(F P m).generator_selfAdjoint,(F P m).resolvent_add_generator⟩

private theorem inverse_real {E W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {T : Heat.ClosedForm E W} (A : T.Conjugation) (u : A.generator.domain) :
    A.resolvent (u.val + A.generator u) = u.val := by
  obtain ⟨x,rfl⟩ := A.resolventEquiv.surjective u
  rw [A.generator_resolvent]
  change A.resolvent (A.resolvent x + (x - A.resolvent x)) = A.resolvent x
  rw [add_sub_cancel]

theorem real_domain :
    let A := realF P m
    A.generator.domain = A.resolvent.range ∧
    (∀ x : A.ambient.fixed, x ∈ A.generator.domain ↔ x.val ∈ (F P m).generator.domain) ∧
    ∀ u : A.generator.domain, A.resolvent (u.val + A.generator u) = u.val := by
  intro A
  exact ⟨rfl,A.mem_resolvent_range,inverse_real A⟩

def div (G : (bundle P m).Form) : (bundle P m).Section :=
  -(bundle P m).formalAdjoint P G

theorem div_formula (G : (bundle P m).Form) (x : X) :
    div P m G x = ∑ i, ∑ j, ((P.matrix x)⁻¹ i j : ℂ) •
      (bundle P m).induced P G x i j := neg_neg _

def lap (u : (F P m).generator.domain) := -(F P m).generator u

theorem trace (s : (bundle P m).Section) :
    (bundle P m).laplacian P s = div P m ((bundle P m).cov s) := rfl

theorem lap_test (s : (bundle P m).tests) :
    let B := bundle P m
    ∃ h : B.testClass P s ∈ (F P m).generator.domain,
      lap P m ⟨B.testClass P s,h⟩ = B.testClass P ⟨_,B.laplacian_test P s⟩ := by
  intro B
  obtain ⟨h,_,he⟩ := (B.differential_generator P s).1
  exact ⟨h,neg_eq_iff_eq_neg.mpr he⟩

theorem lap_weak (s : (bundle P m).tests) (u : (F P m).generator.domain) :
    let B := bundle P m
    ⟪B.testClass P s,lap P m u⟫_ℂ = ⟪B.testClass P ⟨_,B.laplacian_test P s⟩,u.val⟫_ℂ := by
  intro B
  have he := (B.differential_generator P s).2 u
  have hn : (⟨_,B.laplacian_test P s⟩ : B.tests) = -B.adjoint P (B.testDeriv s) := rfl
  rw [lap,inner_neg_right,hn,map_neg,inner_neg_left]
  exact congrArg Neg.neg (he.1.trans he.2)

end Curvature.Initial.TensorLeaf
