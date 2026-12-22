import Curvature.Optical.Massive.Slice.Equation
import Curvature.Optical.Massive.Slice.Morrey.Product
import Curvature.Optical.Massive.Slice.Localization

/-!
# The localized gradient equation

Localization adds the derivative of the cutoff contracted with
the old gradient. The first inverse uses only local boundedness
of the smooth curvature. A second estimate uses the global
negative half-order norm and the newly available supremum.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Slice

open Sharp (X Cutoff)
open Sobolev (Hs Gradient HasWeakGradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open Initial.PlanarMultipliers
open Initial.ForcedStrip.Norms (Horizontal Represents testProduct testProduct_apply)
open Initial.ForcedStrip.Measurable (testMap)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

open Sobolev (L2Class)
open Graph (Models Shifted)
open Graph (physical_as physical_ae)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [FiniteDimensional ℂ W]
    {C₀ h η C : ℝ} {D : Block W} {P : Small C₀ h η} {d : ℂ}
    {F : Hs 1 2 W} {G : L2Class 2 (Gradient 2 W)} {r : Hs (-(1/2)) 2 (Gradient 2 W)}
    {B M : ℝ} {a : X}

def sourceCost (C B : ℝ) := Graph.Perturbation.scalarCost * B * (2*C) + 8*B*(4*C)

def curvatureCost (C₀ : ℝ) (D : Block W) := ‖Hessian.C D‖ * vectorCost C₀ W

abbrev cut (K : Localization.Cutoff a B) (G : L2Class 2 (Gradient 2 W)) :=
  multiply K.smooth.continuous (.id ℂ _) (list G)

omit [FiniteDimensional ℂ W] [CompleteSpace W] in
theorem cut_ae (K : Localization.Cutoff a B) (G : L2Class 2 (Gradient 2 W)) :
    (cut K G).repr =ᵐ[volume] fun x => K.θ x • G x := by
  refine (multiply_ae K.smooth.continuous (.id ℂ _) (list G)).trans ?_
  exact (list_ae G).mono fun x hx => congrArg (K.θ x • ·) hx

omit [FiniteDimensional ℂ W] [CompleteSpace W] in
theorem cut_mem (K : Localization.Cutoff a B) (G : L2Class 2 (Gradient 2 W)) :
    MemLp (cut K G).repr 2 volume :=
  K.mem (U := list G) ((Lp.memLp G).ae_eq (list_ae G).symm)

theorem Data.localize (H : Data D P C d F G r M) (hD : D.Clifford)
    (χ : Cutoff) (K : Localization.Cutoff a B) (hB : 1 ≤ B) :
    ∃ t : Hs (-(1/2)) 2 (Gradient 2 W), ‖t‖ ≤ sourceCost C B * M ∧
      D.extra.weakExpr P.toPlane (cut K G) + d • L1Loc.injection (cut K G) =
        complexInjection (-(1/2)) t + Hessian.scalar K.smooth
          (Hessian.scalar (Hessian.gauss_smooth P.toPlane)
            (Hessian.matrix (Hessian.C D) (complexInjection 1 F))) := by
  obtain ⟨z,hz,he⟩ := Localization.product P hD.extra K.smooth K.derivative
    (list G) G (list_ae G) d
  obtain ⟨y,hy,hy'⟩ := local_source K.smooth χ hB K.bound K.derivative_L2 r
  refine ⟨y+z,?_,?_⟩
  · have hb := zero_le_one.trans hB
    have hc := Graph.Perturbation.scalarCost_pos
    refine (norm_add_le y z).trans ((add_le_add (hy.trans
      (mul_le_mul_of_nonneg_left H.source (by positivity))) (hz.trans
      (mul_le_mul_of_nonneg_left H.gradient (by positivity)))).trans_eq ?_)
    unfold sourceCost
    ring
  have hh := H.equation
  unfold Equation at hh
  unfold cut
  rw [he,hh,map_add,← hy',map_add,add_right_comm]

theorem Data.localized (H : Data D P C d F G r M) (hD : D.Clifford)
    (N : Models D.extra P C) (hd : d = Complex.I ∨ d = -Complex.I)
    (χ : Cutoff) (K : Localization.Cutoff a B) (hB : 1 ≤ B) :
    ∃ (u : Hs 1 2 W) (v : Hs (1/2) 2 (Gradient 2 W)),
      ⇑(Hs.physical zero_le_one u) =ᵐ[volume] (fun x => K.θ x • Hs.physical zero_le_one F x) ∧
      ‖u‖ ≤ (2+B)*‖F‖ ∧
      ⇑(Hs.physical half.1.le v) =ᵐ[volume] (fun x => K.θ x • G x) ∧
      (MemLp (Hs.physical zero_le_one u) ⊤ volume →
        ‖v‖ ≤ 2 * (sourceCost C B * M + curvatureCost C₀ D * η *
          (lpNorm (Hs.physical zero_le_one u) ⊤ volume + ‖u‖))) := by
  obtain ⟨t,ht,he⟩ := H.localize hD χ K hB
  obtain ⟨u,hu,hn⟩ := Morrey.cutoff F K.smooth K.bound K.derivative
  obtain ⟨w,hw⟩ := compact_curvature P K.smooth K.compact (Hessian.C D) F
  obtain ⟨v,hv,_⟩ := recover N hD.extra hd (cut K G) (cut_mem K G) (t+w)
    (by rw [map_add,hw]; exact he)
  refine ⟨u,v,hu,hn,hv.trans (cut_ae K G),fun htop => ?_⟩
  have eq : Equation D.extra P d (cut K G) t (Hessian.C D) u := by
    unfold Equation
    rw [he,scalar_swap,scalar_physical K.smooth zero_le_one F u hu]
  refine (improved N hD.extra hd χ eq htop hv).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add_left ht _) (by norm_num)

end Curvature.Optical.Massive.Slice
