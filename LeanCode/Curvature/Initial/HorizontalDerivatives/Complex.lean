import Curvature.Initial.HorizontalDerivatives.Divergence
import Curvature.Initial.BranchProducts.Derivative

/-!
# Complex representatives in Cartesian coordinates

Both intrinsic derivatives act separately on real and imaginary
parts. The coefficient arrays are real, so the two formulas
recombine without conjugation.
-/

open Filter MeasureTheory Set
open scoped Matrix
open scoped ENNReal Real ContDiff Topology Distributions SchwartzMap RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalDerivatives
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box frame)
open RicciCoordinates (form field Mat)
open Sobolev (Hs axis sum_coord_axis)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz)
open ForcedStrip (Phase)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (Row rowSize CompactTest Smooth SmoothRow CVec Tangent pull hRow hSize RepresentsC)
open ForcedStrip.Measurable (testMap dense)
open HorizontalCalculus (LeafData Coeff)
open PlanarMultipliers (Action)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open ForcedStrip.Leaf (vectorPart gradient divergence)
open Horizontal.FourierDerivative (part)
open IncomingMultipliers (embed)

variable {C ε d : ℝ} {g : Field} {F : Phase} {w : Sphere} {s : ℝ}
    (h : LeafData C ε d g F w s)
local notation "φX" => (fun y => F.X w (s,y))
local notation "γ" => F.gamma g w s
local notation "P" => F.push w s
local notation "Γ" => Chart.christoffel (field g)
local notation "Γ₀" => Chart.christoffel (field γ)

variable {V : CVec} {φ : Ambient → ℂ}

theorem smooth_part (hφ : Smooth F w s φ) (L : ℂ →L[ℝ] ℝ) :
    Smooth F w s (L ∘ φ) := by
  intro x hx
  obtain ⟨O,u,ho,hxO,hu,he⟩ := hφ x hx
  exact ⟨O,L ∘ u,ho,hxO,L.contDiff.comp_contDiffOn hu,fun _ hy => congrArg L (he hy)⟩

theorem smooth_vector (hv : SmoothRow F w s V) (L : ℂ →L[ℝ] ℝ) :
    Smooth F w s (vectorPart L V) := by
  intro x hx
  choose O u ho hm hu he using fun i => hv i x hx
  refine ⟨⋂ i, O i,fun y => WithLp.toLp 2 fun i => L (u i y),
    isOpen_iInter_of_finite ho,mem_iInter.mpr hm,?_,?_⟩
  · exact (contDiffOn_piLp 2).mpr fun i =>
      L.contDiff.comp_contDiffOn ((hu i).mono (iInter_subset O i))
  exact fun y hy => PiLp.ext fun i => congrArg L (he i ⟨mem_iInter.mp hy.1 i,hy.2⟩)

theorem part_real {u : Plane → ℂ} (hu : ContDiff ℝ (∞:ℕ∞ω) u) (L : ℂ →L[ℝ] ℝ)
    (y v : Plane) : fderiv ℝ (L ∘ u) y v = L (fderiv ℝ u y v) :=
  DFunLike.congr_fun (L.hasFDerivAt.comp y (hu.differentiable (by simp) y).hasFDerivAt).fderiv v

theorem combine (z : ℂ) : (z.re : ℂ) + Complex.I * z.im = z := by
  rw [mul_comm]
  exact Complex.re_add_im z

def footL (F : Phase) (w : Sphere) : Ambient →L[ℝ] Plane :=
  Parabolic.Graph.horizontal ∘L euclideanOperator (F.Q w)ᵀ

def entry (F : Phase) (w : Sphere) (i : Fin 2) (j : Fin 3) : ℝ :=
  F.foot w (axis j) i

def horizontal (F : Phase) (w : Sphere) (s : ℝ) (V : CVec) (i : Fin 2) (y : Plane) :=
  ∑ j : Fin 3, (entry F w i j : ℂ) * pull F w s (V j) y

theorem horizontal_part (L : ℂ →L[ℝ] ℝ) (y : Plane) (i : Fin 2) :
    F.foot w (vectorPart L V (φX y)) i = L (horizontal F w s V i y) := by
  let A := (EuclideanSpace.proj (𝕜 := ℝ) i).comp (footL F w)
  change A (vectorPart L V (φX y)) = _
  rw [← sum_coord_axis (vectorPart L V (φX y)),map_sum,horizontal,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,smul_eq_mul,← Complex.real_smul,map_smul,smul_eq_mul,mul_comm]
  rfl

include h

theorem horizontal_smooth (hv : SmoothRow F w s V) (i : Fin 2) :
    ContDiff ℝ (∞:ℕ∞ω) (horizontal F w s V i) :=
  ContDiff.sum fun j _ => contDiff_const.mul (pull_smooth h.time (hv j))

theorem gradient_formula (hφ : Smooth F w s φ) (y : Plane) (i : Fin 3) :
    pull F w s (ForcedStrip.Leaf.gradient F g w φ i) y =
      ∑ j : Fin 2, (P y (axis j) i : ℂ) *
        ∑ k : Fin 2, ((γ y)⁻¹ j k : ℂ) * part k (pull F w s φ) y := by
  have he (L : ℂ →L[ℝ] ℝ) : F.dP g w (L ∘ φ) (φX y) i =
      ∑ j : Fin 2, P y (axis j) i *
        ∑ k : Fin 2, (γ y)⁻¹ j k * L (part k (pull F w s φ) y) := by
    rw [dP_component h (smooth_part hφ L)]
    exact Finset.sum_congr rfl fun j _ => congrArg (P y (axis j) i * ·)
      (Finset.sum_congr rfl fun k _ => congrArg ((γ y)⁻¹ j k * ·)
        (part_real (pull_smooth h.time hφ) L y (axis k)))
  change (F.dP g w (Complex.reCLM ∘ φ) (φX y) i : ℂ) +
    Complex.I * (F.dP g w (Complex.imCLM ∘ φ) (φX y) i : ℂ) = _
  rw [he,he]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  generalize part k (pull F w s φ) y = z
  rw [show (Complex.reCLM z) = z.re from rfl,show (Complex.imCLM z) = z.im from rfl]
  linear_combination ((P y (axis j) i : ℂ) * ((γ y)⁻¹ j k : ℂ)) * (combine z)

theorem divergence_formulaC (hv : SmoothRow F w s V) (ht : Tangent F w s V) (y : Plane) :
    pull F w s (ForcedStrip.Leaf.divergence F g w V) y =
      ((F.rho g w s y)⁻¹ : ℝ) * (∑ i, part i
        (embed (F.rho g w s) * horizontal F w s V i) y) := by
  let A (i : Fin 2) := embed (F.rho g w s) * horizontal F w s V i
  have hA (i) : ContDiff ℝ (∞:ℕ∞ω) (A i) :=
    (Complex.ofRealCLM.contDiff.comp h.weight.1).mul (horizontal_smooth h hv i)
  have he (L : ℂ →L[ℝ] ℝ) (ha : ∀ t, F.du w (φX t) (vectorPart L V (φX t)) = 0) :
      F.divP g w (vectorPart L V) (φX y) =
        (F.rho g w s y)⁻¹ * ∑ i, L (part i (A i) y) := by
    let Y := fun t => F.foot w (vectorPart L V (φX t))
    have hy : ContDiff ℝ (∞:ℕ∞ω) Y :=
      (footL F w).contDiff.comp (pull_smooth h.time (smooth_vector hv L))
    have hp (i : Fin 2) : (fun t => F.rho g w s t * Y t i) = L ∘ A i := by
      funext t
      unfold Y
      unfold A
      rw [horizontal_part,Function.comp_apply,Pi.mul_apply,embed,← Complex.real_smul,
        map_smul,smul_eq_mul]
    rw [divergence_formula h (smooth_vector hv L) hy (fun t => (push_foot h t _ (ha t)).symm)]
    refine congrArg ((F.rho g w s y)⁻¹ * ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [hp]
    exact part_real (hA i) L y _
  change (F.divP g w (vectorPart Complex.reCLM V) (φX y) : ℂ) +
    Complex.I * (F.divP g w (vectorPart Complex.imCLM V) (φX y) : ℂ) =
    ((F.rho g w s y)⁻¹ : ℝ) * (∑ i, part i (A i) y : ℂ)
  rw [he Complex.reCLM (fun t => (ht _ (mem F w h.time t)).1),
    he Complex.imCLM (fun t => (ht _ (mem F w h.time t)).2)]
  simp only [Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ * ((part i (A i) y).re : ℂ) + _ * (_ * ((part i (A i) y).im : ℂ)) = _
  linear_combination (((F.rho g w s y)⁻¹ : ℝ) : ℂ) * (combine (part i (A i) y))

end Curvature.Initial.HorizontalDerivatives
