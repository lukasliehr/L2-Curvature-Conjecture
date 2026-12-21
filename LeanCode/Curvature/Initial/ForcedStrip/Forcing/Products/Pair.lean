import Curvature.Initial.ForcedStrip.Forcing.Cancellation.Source
import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise.Products

/-!
# Differentiating a metric pairing of two strip tensors

For Lemma 49.16 (`st:initial-angular:r-forcing`), express the full
pairing as the trace of the contraction in one slot. Differentiate
the trace by metric compatibility, avoiding derivatives of the
pointwise orthonormal frame.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field Mat form_symm)
open Continuity (length frame)
open VectorTrace VectorTrace.Elliptic
open Norms (magnitude)
open Low (vectorSize kArray)
open LapseMultipliers (length_sq)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient}

local notation "N" => F.N g w
local notation "a" => F.a g w
local notation "W" => F.W w g d
local notation "v₁" => F.v w g d
local notation "T" => F.T₁ w g d
local notation "θ" => F.thetaArray g w
local notation "α" => F.alpha g w
local notation "p" => F.dP g w (F.a g w)
local notation "q" => F.q g w
local notation "r" => F.r w g d
local notation "U" => F.vectorN g w W
local notation "Dₙ" => F.nScalar g w
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

namespace Products

abbrev Two := AmbientTensor 0 2

def components : Chart.Form Ambient →L[ℝ] Two :=
  LinearMap.toContinuousLinearMap {
    toFun A := WithLp.toLp 2 fun I => A (Sobolev.axis (I.2 0)) (Sobolev.axis (I.2 1))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem components_eq (A : Chart.Form Ambient) : covTwo (components A) = A := by
  ext u v
  rw [← Sobolev.sum_coord_axis u,← Sobolev.sum_coord_axis v]
  simp only [map_sum,map_smul,sum_apply,smul_apply,covTwo_axis]
  rfl

def partialPair (g : Field) (A B : Ambient → Two) (x : Ambient) : Two :=
  components ((covTwo (A x)).bilinearComp (ContinuousLinearMap.id ℝ _) (sharp (g x) (B x)))

theorem partial_apply (g : Field) (A B : Ambient → Two) (x Y Z : Ambient) :
    covTwo (partialPair g A B x) Y Z = covTwo (A x) Y (sharp (g x) (B x) Z) := by
  rw [partialPair,components_eq]
  rfl

def pair (G : Mat 3) (A B : Two) :=
  ∑ i, covTwo A (frame G i) (sharp G B (frame G i))

theorem pair_trace (g : Field) (A B : Ambient → Two) (x : Ambient) :
    VectorTrace.trace g (partialPair g A B) x = pair (g x) (A x) (B x) := by
  simp only [VectorTrace.trace,pair,partial_apply]

theorem pair_frame {G : Mat 3} (hp : G.PosDef) (A B : Two) :
    pair G A B = ∑ i, ∑ j, covTwo A (frame G i) (frame G j) * covTwo B (frame G i) (frame G j) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  let Z := sharp G B (frame G i)
  have he := congrArg (covTwo A (frame G i)) (Continuity.frame_resolution hp Z)
  simp only [map_sum,map_smul,smul_eq_mul,form_symm
    (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian) (frame G _) Z] at he
  unfold Z at he
  simp only [sharp_pair hp] at he
  exact he.symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

variable {A B : Ambient → Two} (hA : Regular (F.S w) A) (hB : Regular (F.S w) B)

include H hB

theorem regular_sharp (Z : Ambient) :
    Regular (F.S w) (fun y => sharp (g y) (B y) Z) :=
  ((H.ambient.joint_inverse F).restrict w).apply
    ((hB.post covTwoL.contDiff).apply ((JointRegular.constant (F := F) Z).restrict w))

theorem sharp_derivative (hx : x ∈ F.S w) (Y Z : Ambient) :
    F.vectorD g w (fun z => sharp (g z) (B z) Z) x Y =
      sharp (g x) (F.tensorD g w B x Y) Z +
        sharp (g x) (B x) (Chart.christoffel (field g) x Y Z) := by
  let V := fun z => sharp (g z) (B z) Z
  have hp := H.ambient.data.positive
  have hg := (contDiffOn_univ.mp (Local.of_radius H.ambient.data).patch.chart.smooth
    ).differentiable (by simp) x
  have hv := ((regular_sharp H hB Z).smooth.differentiableOn (by simp) _ hx).hasFDerivWithinAt
  have hb := covTwoL.hasFDerivAt.comp_hasFDerivWithinAt x
    (hB.smooth.differentiableOn (by simp) _ hx).hasFDerivWithinAt
  have hz := (hasFDerivAt_const (𝕜 := ℝ) Z x).hasFDerivWithinAt (s := F.S w)
  have he : (fun z => field g z (V z)) = (fun z => (covTwoL ∘ B) z Z) := by
    funext z; ext1 t; exact sharp_pair (hp z) _ _ _
  have hh := (hg.hasFDerivAt.hasFDerivWithinAt.clm_apply hv).fderivWithin (F.unique w x hx)
  rw [he,(hb.clm_apply hz).fderivWithin (F.unique w x hx)] at hh
  apply (RicciCoordinates.form_invertible (hp x).det_pos.ne').injective
  ext1 t
  have hd := DFunLike.congr_fun (DFunLike.congr_fun hh Y) t
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    zero_apply,map_zero,zero_add] at hd
  rw [(Local.of_radius H.ambient.data).patch.chart.compatible (mem_univ _),
    show field g x = form (g x) from rfl,sharp_pair (hp x)] at hd
  rw [Phase.vectorD,map_add,map_add,add_apply,add_apply,sharp_pair (hp x),sharp_pair (hp x),
    covTwo_tensorD]
  rw [covTwoL_apply] at hd
  linear_combination -hd

include hA

theorem regular_partial : Regular (F.S w) (partialPair g A B) := by
  let C := fun z : Chart.Form Ambient × ((Ambient →L[ℝ] ℝ) →L[ℝ] Ambient) × Chart.Form Ambient =>
    components (z.1.bilinearComp (ContinuousLinearMap.id ℝ _) (z.2.1.comp z.2.2))
  have hc : ContDiff ℝ ∞ C := by
    apply (contDiff_piLp 2).mpr
    intro I
    change ContDiff ℝ ∞ (fun z : Chart.Form Ambient ×
      ((Ambient →L[ℝ] ℝ) →L[ℝ] Ambient) × Chart.Form Ambient =>
      z.1 (Sobolev.axis (I.2 0)) (z.2.1 (z.2.2 (Sobolev.axis (I.2 1)))))
    fun_prop
  exact (regular_prod (hA.post covTwoL.contDiff)
    (regular_prod ((H.ambient.joint_inverse F).restrict w) (hB.post covTwoL.contDiff))).post hc

theorem partial_derivative (hx : x ∈ F.S w) (Y Z S : Ambient) :
    covTwo (F.tensorD g w (partialPair g A B) x Y) S Z =
      covTwo (F.tensorD g w A x Y) S (sharp (g x) (B x) Z) +
      covTwo (A x) S (sharp (g x) (F.tensorD g w B x Y) Z) := by
  have hs := (JointRegular.constant (F := F) S).restrict w
  have hz := (JointRegular.constant (F := F) Z).restrict w
  have he := FirstNormal.covTwo_product (regular_partial H hA hB) hs hz hx g Y
  simp only [partial_apply] at he
  have hu := FirstNormal.covTwo_product hA hs (regular_sharp H hB Z) hx g Y
  rw [sharp_derivative H hB hx,map_add] at hu
  simp only [Phase.vectorD,fderivWithin_const_apply,zero_apply,zero_add] at he hu
  linear_combination hu - he

theorem N_pair (hx : x ∈ F.S w) :
    Dₙ (VectorTrace.trace g (partialPair g A B)) x =
      pair (g x) (F.tensorN g w A x) (B x) + pair (g x) (A x) (F.tensorN g w B x) := by
  rw [F.nScalar_eq H.ambient.data.positive,J_trace_ambient H (regular_partial H hA hB) hx]
  simp only [J_pair H,partial_derivative H hA hB hx,Finset.sum_add_distrib]
  rfl

end Products
end Curvature.Initial.ForcedStrip.Forcing
