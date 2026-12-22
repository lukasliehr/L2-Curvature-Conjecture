import Curvature.Optical.CutTrace.Abelian
import Curvature.Optical.CutTrace.Rows
import Curvature.Optical.Hodge.Analysis.Tensor
import Curvature.Sharp.Frame.Omega

/-!
# Negative half-order control of frame derivatives

The derivative is first taken weakly in the fixed parameter axes.
The moving frame entries multiply these distributions. The correction
from each covariant slot is a product of two leaf L⁴ functions, so the
same estimate applies to the actual section covariant derivative.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.CutTrace

open Sharp (X time slab)
open Sharp.Frame (basis SlabField Word Smooth ListSpace)
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s K η t B : ℝ} (H : Hodge.Setting s E M) {z : Base}

local notation "W" => ClosedData.cylinder 0 s X
local notation "I" => 𝓘(ℝ,X)

structure LeafBound (f : X → ℝ) (B : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  half : Weak (1/2) f B
  four : eLpNorm f 4 volume ≤ ENNReal.ofReal B

variable {r : ℕ}

def read (F : SlabField 0 r) (w : Word r) (t : ℝ) (x : X) :=
  value (F (t,x)) (H.e t x ∘ w)

def grad (F : SlabField 0 r) (ht : t ∈ Icc 0 s) (i : Pair) (w : Word r) (x : X) :=
  value (H.spatial F ht x (H.e t x i)) (H.e t x ∘ w)

theorem read_one (F : SlabField 0 1) (w : Word 1) (t : ℝ) :
    read H F w t = fun x => first H F (w 0) (t,x) := by
  funext x
  rw [read,value_one]
  rfl

theorem read_two (F : SlabField 0 2) (w : Word 2) (t : ℝ) :
    read H F w t = fun x => second H F (w 0) (w 1) (t,x) := by
  funext x
  rw [read,value_two]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem grad_formula {F : SlabField 0 r} (ht : t ∈ Icc 0 s)
    (hs : ∀ w, ContDiff ℝ ∞ (read H F w t)) (x : X) (i : Pair) (w : Word r) :
    grad H F ht i w x =
      (∑ j, entry H i j (t,x) * fderiv ℝ (read H F w t) x (Sobolev.axis j)) -
      ∑ k, ∑ j, H.omega ht i j (w k) x * read H F (Function.update w k j) t x := by
  letI := tangent_finite I x
  let Y : Tensor.Field X X 0 r := fun y => F (t,y)
  let a := H.encode t Y
  have ha : ContDiff ℝ ∞ a := (contDiff_piLp 2).mpr hs
  have hy : Tensor.RegularOn basis ∞ Y univ := by
    rw [← H.decode_encode t Y]
    exact H.decode_regular ht ha
  have hc := H.gradient_components ht hy x i w
  rw [← value_insert,Tensor.covariantDerivative_insert] at hc
  change H.conn ht a x i w = _ at hc
  rw [Hodge.Setting.conn,PiLp.sub_apply,Hodge.Components.action_apply] at hc
  refine hc.symm.trans (congrArg₂ (· - ·) ?_ rfl)
  let L : ListSpace r →L[ℝ] ℝ := EuclideanSpace.proj w
  have hd : fderiv ℝ (read H F w t) x = L.comp (fderiv ℝ a x) :=
    (L.hasFDerivAt.comp x (ha.differentiable (by simp) x).hasFDerivAt).fderiv
  change L (fderiv ℝ a x (H.e t x i)) = _
  conv_lhs => rw [← Sobolev.sum_coord_axis (H.e t x i)]
  simp only [map_sum,map_smul,smul_eq_mul,hd,ContinuousLinearMap.comp_apply,entry]

def gradientCost (K B : ℝ) (r : ℕ) := 2 * (multiplierCost K * B) + r * (2 * (K*B))

namespace Assumptions

variable {H} {P : Planar.Geometry K s} (h : Assumptions H P η)
include h

theorem omega_bound (ht : t ∈ Icc 0 s) (i j k : Pair) :
    eLpNorm (H.omega ht i j k) 4 volume ≤ ENNReal.ofReal K := by
  let L := P.leaf t ht
  have hγ : (fun y => H.γ (t,y)) = L.P.g :=
    funext fun y => (h.metric (t,y) (ClosedData.mem ht)).symm
  have he : H.e t = L.e := funext fun y => (h.frame (t,y) (ClosedData.mem ht)).symm
  have heq (x : X) : H.omega ht i j k x = L.omega x (L.e x i) j k := by
    change H.γ (t,x) ((H.γ_metric ht).vectorDerivative (H.axis t k) x (H.e t x i)) (H.e t x j) = _
    rw [axis_derivative H ht,he,hγ,← h.metric (t,x) (ClosedData.mem ht)]
    rfl
  refine le_trans (eLpNorm_mono (g := L.length) fun x => ?_) L.bound
  rw [heq,Real.norm_of_nonneg (L.length_nonneg x)]
  apply le_of_sq_le_sq _ (L.length_nonneg x)
  rw [Real.norm_eq_abs,sq_abs,L.square_length]
  have h₀ (a b) : 0 ≤ L.omega x (L.e x a) b k ^ 2 := sq_nonneg _
  exact (Finset.single_le_sum (f := fun b => L.omega x (L.e x i) b k ^ 2)
    (fun b _ => h₀ i b) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (f := fun c => ∑ b, L.omega x (L.e x i) b c ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans
          (Finset.single_le_sum (f := fun a => ∑ c, ∑ b, L.omega x (L.e x a) b c ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)))

theorem grad_bound {F : SlabField 0 r} (ht : t ∈ Icc 0 s)
    (hf : ∀ w, LeafBound (read H F w t) B) (i : Pair) (w : Word r) :
    Weak (-(1/2)) (grad H F ht i w) (gradientCost K B r) := by
  have ht₁ := (hf w).half
  have h₁ (j : Pair) := (ht₁.half_derivative (hf w).smooth j).coeff
    (h.entry_coeff ht i j) (.inr rfl)
  have h₂ (k : Fin r) (j : Pair) := product_negative (H.omega_smooth ht i j (w k)).continuous
    (hf (Function.update w k j)).half.continuous h.pos.le ht₁.nonneg
      (h.omega_bound ht i j (w k)) (hf (Function.update w k j)).four
  have he := (Weak.sum₂ h₁).sub (Weak.sum (fun k => Weak.sum₂ (h₂ k)))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  rw [show grad H F ht i w = _ from funext (fun x =>
    grad_formula H ht (fun w => (hf w).smooth) x i w)]
  exact he

theorem gradOne_bound {F : SlabField 0 1} (ht : t ∈ Icc 0 s)
    (hf : ∀ j, LeafBound (fun x => first H F j (t,x)) B) (i j : Pair) :
    Weak (-(1/2)) (gradOne H F ht i j) (gradientCost K B 1) := by
  have hh (w) : LeafBound (read H F w t) B := by rw [read_one]; exact hf _
  have he : gradOne H F ht i j = grad H F ht i (fun _ => j) := by
    funext x
    rw [grad,value_one]
    rfl
  rw [he]
  exact h.grad_bound ht hh _ _

theorem gradTwo_bound {F : SlabField 0 2} (ht : t ∈ Icc 0 s)
    (hf : ∀ i j, LeafBound (fun x => second H F i j (t,x)) B) (i j k : Pair) :
    Weak (-(1/2)) (gradTwo H F ht i j k) (gradientCost K B 2) := by
  have hh (w) : LeafBound (read H F w t) B := by rw [read_two]; exact hf _ _
  have he : gradTwo H F ht i j k = grad H F ht i ![j,k] := by
    funext x
    rw [grad,value_two]
    rfl
  rw [he]
  exact h.grad_bound ht hh _ _

end Assumptions
end Curvature.Optical.CutTrace
