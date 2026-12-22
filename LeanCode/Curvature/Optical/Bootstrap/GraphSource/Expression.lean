import Curvature.Optical.Bootstrap.GraphSource.Geometry

/-!
# Product rule for the first massive block

Compute the signed two-component adjoint on the actual datum.
The two lapse derivatives cancel the two additional terms in
the remainder. The calculation is spatial, so the resulting
formula holds on both caps as well.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphSource

open Sharp (X Cutoff time slab)
open Sharp.Frame (ListSpace basis)
open Massive (W₁ Covector ScalarPair)
open Sobolev (L2Class Hs)
open Sobolev.VectorDistribution (complexInjection L1Loc Test)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s t : ℝ} (A : SmallFace C p K₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

open CutTrace (first second betaBar sigma)
open Massive (block₁ block₁_expr D₁ D₁Star covectorGrad)

def partialSlot (g : PlaneEvent → ℝ) (i : Fin 2) (z : PlaneEvent) :=
  fderiv ℝ (fun x => g (z.1,x)) z.2 (A.setting.e z.1 z.2 i)

def adjointEntry (i : Fin 2) (z : PlaneEvent) :=
  -partialSlot A (A.setting.n * A.setting.ρ) i z +
    orientation i * partialSlot A (A.setting.n * sigma A.setting) (flipIndex i) z

theorem slot_product {g : PlaneEvent → ℝ} (hg : ContDiffOn ℝ ∞ g (Planar.strip s))
    {z : PlaneEvent} (hz : z ∈ Planar.strip s) (i : Fin 2) :
    partialSlot A (A.setting.n * g) i z = A.setting.n z *
      (partialSlot A g i z + first A.setting A.v i z * g z) := by
  have hn := (CutTrace.smooth_slice A.setting.n_smooth hz.1).differentiable (by simp) z.2
  have h := (CutTrace.smooth_slice hg hz.1).differentiable (by simp) z.2
  have hd : partialSlot A A.setting.n i z =
      A.setting.n z * first A.setting A.v i z := by
    exact (Hodge.Geometry.dP_eval A.setting.n z (A.setting.e z.1 z.2 i)).symm.trans
      (A.setting.dn_eq hz _)
  simp only [partialSlot,Pi.mul_apply,fderiv_fun_mul hn h,add_apply,smul_apply,smul_eq_mul] at hd ⊢
  rw [hd]
  ring

def transportEntry (i : Fin 2) (z : PlaneEvent) := A.setting.n z * (
  -partialSlot A A.setting.ρ i z + orientation i * partialSlot A (sigma A.setting) (flipIndex i) z +
  (A.setting.defect z - A.tau z) * betaBar A.setting i z +
  2 * ∑ j, second A.setting A.HBar i j z * first A.setting A.setting.β j z +
  3 * first A.setting A.setting.kappaBar i z * A.setting.ρ z -
  3 * orientation i * first A.setting A.setting.kappaBar (flipIndex i) z * sigma A.setting z)

theorem cancellation {z : PlaneEvent} (hz : z ∈ Planar.strip s) (i : Fin 2) :
    adjointEntry A i z + errorEntry A i z = transportEntry A i z := by
  rw [adjointEntry,errorEntry_eq,slot_product A (rho_smooth A) hz,
    slot_product A (sigma_smooth A) hz,b₀,transportEntry]
  ring

def fields (t : ℝ) (x : X) := (datum A (t,x)).ofLp.1

theorem differential (ht : t ∈ Icc 0 s) (i j : Fin 2) (g : PlaneEvent → ℝ)
    (he : ∀ x, fields A t x j = (g (t,x) : ℂ)) (hg : ContDiffOn ℝ ∞ g (Planar.strip s))
    (x : X) :
    fderiv ℝ (fields A t) x (A.setting.e t x i) j = (partialSlot A g i (t,x) : ℂ) := by
  let R : ScalarPair →L[ℝ] ℂ := (EuclideanSpace.proj j : ScalarPair →L[ℂ] ℂ).restrictScalars ℝ
  have h : DifferentiableAt ℝ (fields A t) x :=
    (WithLp.fstL 2 ℂ ScalarPair Covector).differentiableAt.restrictScalars ℝ |>.comp x
      ((CutTrace.smooth_slice (datum_smooth A) ht).differentiable (by simp) x)
  have heq : R ∘ fields A t = Complex.ofRealCLM ∘ (fun y => g (t,y)) := funext he
  have hd := congrArg (fun f : X → ℂ => fderiv ℝ f x) heq
  rw [fderiv_comp _ R.differentiableAt h,R.fderiv,fderiv_comp _
    Complex.ofRealCLM.differentiableAt ((CutTrace.smooth_slice hg ht).differentiable (by simp) x),
    Complex.ofRealCLM.fderiv] at hd
  exact DFunLike.congr_fun hd _

theorem expression (t : Time s) (x : X) :
    block₁.expr (A.family.slice t).toPlane (fun y => datum A (t,y)) x + error A (t,x) =
      WithLp.toLp 2 (0,WithLp.toLp 2 fun i => (transportEntry A i (t,x) : ℂ)) := by
  let L : Massive.Coordinates := (A.family.slice t).toPlane
  have hs := (CutTrace.smooth_slice (datum_smooth A) t.property).differentiable (by simp) x
  have h₀ : D₁ L (fun _ => 0) x = 0 := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [D₁,covectorGrad]
  have hr (i : Fin 2) := differential A t.property i 0 (A.setting.n * A.setting.ρ)
    (fun _ => rfl) (A.setting.n_smooth.mul (rho_smooth A)) x
  have hv (i : Fin 2) := differential A t.property i 1 (A.setting.n * sigma A.setting)
    (fun _ => rfl) (A.setting.n_smooth.mul (sigma_smooth A)) x
  have h₁ (i : Fin 2) : D₁Star L (fields A t) x i = (adjointEntry A i (t,x) : ℂ) := by
    have hL : L.e = A.setting.e t := rfl
    fin_cases i <;> simp [D₁Star,hL,hr,hv,adjointEntry,orientation,flipIndex,sub_eq_add_neg]
  rw [block₁_expr _ hs,error_eq]
  change WithLp.toLp 2 (D₁ L (fun _ => 0) x,D₁Star L (fields A t) x) + _ = _
  rw [h₀]
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · simp
  apply PiLp.ext
  intro i
  change D₁Star L (fields A t) x i + (errorEntry A i (t,x) : ℂ) = _
  rw [h₁,← Complex.ofReal_add,cancellation A (ClosedData.mem t.property)]
  rfl

end Curvature.Optical.Bootstrap.GraphSource
