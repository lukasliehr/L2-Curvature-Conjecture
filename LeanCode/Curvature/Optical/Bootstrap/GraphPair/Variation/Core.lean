import Curvature.Optical.Bootstrap.Face
import Curvature.Optical.Massive.Commutator
import Curvature.Optical.Massive.Correction.Bilinear.Basic
import Curvature.Optical.Massive.FaceTraces.Ordinary

/-!
# Variation of the first shift on a fixed smooth input

For step 2 of `st:fd113-1:graph-pair` use the parallel list throughout.
The derivative falls only on the gradient coefficients. The two
bilinear maps below put the fourth-power factor first in each case.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphPair

open Sharp (X Cutoff)
open Massive (W₁ block₁)
open Massive.Correction.Bilinear (One Two twistList)
open Massive.FaceTraces (B grad)
open Sobolev (L2Class Hs Gradient)
open Sobolev.VectorDistribution (L1Loc)
open Heat (Profiles)
open Heat.Parameter (Time)
open SectionCurl.Commutator (D T D_time D_smooth)

variable {C : Cutoff} {p : Profiles} {K₀ h η s G : ℝ} (A : SmallFace C p K₀ h η s)
    (N : ∀ t, Massive.Graph.Models block₁ (A.family.slice t) G)
    {f : X → W₁} {u : Hs 1 2 W₁}

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

local notation "J" => Time.Domain.closedInterval A.duration
local notation "U" => Planar.strip s

namespace Variation

def strainTerm : Two →L[ℝ] Gradient 2 W₁ →L[ℝ] W₁ :=
  -(((ContinuousLinearMap.compL ℝ _ _ _) (block₁.A.restrictScalars ℝ)).comp (Massive.Correction.Bilinear.act W₁))

def torsionTerm : W₁ →L[ℝ] One →L[ℝ] W₁ :=
  (((ContinuousLinearMap.compL ℝ _ _ _) (block₁.A.restrictScalars ℝ)).comp
    (twistList block₁)).flip

theorem strainTerm_eq (z : PlaneEvent) (v : Gradient 2 W₁) :
    strainTerm (A.setting.list A.setting.K z) v =
      block₁.A (-Massive.Commutator.deformation A.setting z v) := by
  rw [map_neg]
  change -block₁.A (Massive.Correction.Bilinear.act W₁ _ v) = _
  congr 2
  refine PiLp.ext fun i => ?_
  rw [Massive.Correction.Bilinear.act_apply]
  simp only [Massive.Correction.Bilinear.second_list]
  rfl

theorem torsionTerm_eq (z : PlaneEvent) (v : W₁) :
    torsionTerm v (A.setting.list A.setting.torsionQ z) =
      block₁.A (Massive.Commutator.b (block₁.S.restrictScalars ℝ)
        (fun i => Massive.Commutator.Q A.setting i z) v) := by
  change block₁.A (twistList block₁ _ v) = _
  apply congrArg block₁.A
  refine PiLp.ext fun i => ?_
  rw [Massive.Correction.Bilinear.twistList_apply,Massive.Correction.b_apply]
  simp only [Massive.Correction.Bilinear.read_list]
  rfl

def fixed (f : X → W₁) (z : PlaneEvent) := f z.2

theorem fixed_smooth (hf : ContDiff ℝ ∞ f) : ContDiffOn ℝ ∞ (fixed f) U :=
  (hf.comp contDiff_snd).contDiffOn

def rows (f : X → W₁) :=
  Massive.Commutator.grad A.setting (block₁.S.restrictScalars ℝ) (fixed f)

theorem rows_smooth (hf : ContDiff ℝ ∞ f) : ContDiffOn ℝ ∞ (rows A f) U :=
  Massive.Commutator.grad_smooth A.setting _ (fixed_smooth hf)

theorem rows_eq (hf : ContDiff ℝ ∞ f) (t : Time s) (x : X) :
    rows A f (t,x) = block₁.grad (A.family.slice t).toPlane f x :=
  Massive.Commutator.block_gradient A.setting block₁ (fixed_smooth hf) t x

theorem rows_ae (hf : ContDiff ℝ ∞ f) (he : ⇑(Hs.physical zero_le_one u) =ᵐ[volume] f)
    (t : Time s) : ⇑(grad (N t) u) =ᵐ[volume] fun x => rows A f (t,x) := by
  have hh := (N t).gradient.out_smooth u hf he
  rw [← Massive.Graph.physical_as le_rfl] at hh
  have h₁ := Massive.Graph.physical_ae le_rfl ((N t).gradient.out u)
  rw [Hs.physical_zero] at h₁
  refine h₁.symm.trans ?_
  rw [L1Loc.injection_injective hh]
  exact (L1Loc.repr_ofFunction ℂ _).trans (.of_forall fun x => (rows_eq A hf t x).symm)

private theorem time_zero (hf : ContDiff ℝ ∞ f) {z : PlaneEvent} (hz : z ∈ U) :
    D J T (fixed f) z = 0 := by
  have ht := D_time («J» := J) (fixed_smooth hf) hz
  have hu := (J).uniqueDiff _ hz.1
  exact (ht.derivWithin hu).symm.trans ((hasDerivWithinAt_const _ _ (f z.2)).derivWithin hu)

theorem zero_gradient (hf : ContDiff ℝ ∞ f) (t : Time s) (x : X) :
    Massive.Commutator.grad A.setting (block₁.S.restrictScalars ℝ)
      (D J T (fixed f)) (t,x) = 0 := by
  have he : SectionCurl.Commutator.slice (D J T (fixed f)) t = fun _ => 0 :=
    funext fun _ => time_zero A hf (ClosedData.mem t.property)
  rw [Massive.Commutator.block_gradient A.setting block₁ (D_smooth («J» := J) T (fixed_smooth hf)),he]
  refine PiLp.ext fun i => ?_
  simp [Massive.Block.grad_apply]

end Variation

open Variation (fixed rows strainTerm torsionTerm)

def coreShift (f : X → W₁) (z : PlaneEvent) :=
  block₁.A (rows A f z) + Complex.I • f z.2

def coreVariation (f : X → W₁) := D J T (coreShift A f)

theorem coreShift_smooth (hf : ContDiff ℝ ∞ f) : ContDiffOn ℝ ∞ (coreShift A f) U :=
  ((block₁.A.restrictScalars ℝ).contDiff.comp_contDiffOn (Variation.rows_smooth A hf)).add
    ((contDiffOn_const (c := Complex.I)).smul (Variation.fixed_smooth hf))

theorem coreVariation_smooth (hf : ContDiff ℝ ∞ f) : ContDiffOn ℝ ∞ (coreVariation A f) U :=
  D_smooth («J» := J) T (coreShift_smooth A hf)

theorem coreShift_time (hf : ContDiff ℝ ∞ f) (t : Time s) (x : X) :
    HasDerivWithinAt (fun r => coreShift A f (r,x)) (coreVariation A f (t,x)) (Icc 0 s) t :=
  D_time («J» := J) (coreShift_smooth A hf) (z := (t,x)) (ClosedData.mem t.property)

theorem coreShift_ae (hf : ContDiff ℝ ∞ f) (he : ⇑(Hs.physical zero_le_one u) =ᵐ[volume] f)
    (t : Time s) : ⇑((B (N t)).symm u) =ᵐ[volume] fun x => coreShift A f (t,x) := by
  rw [Massive.FaceTraces.shift_apply (N t) Massive.clifford₁]
  exact (Lp.coeFn_add _ _).trans (((block₁.A.coeFn_compLpL _).trans
    ((Variation.rows_ae A N hf he t).fun_comp block₁.A)).add
      ((Lp.coeFn_smul _ _).trans (he.const_smul Complex.I)))

theorem coreVariation_eq (hf : ContDiff ℝ ∞ f) (t : Time s) (x : X) :
    coreVariation A f (t,x) =
      strainTerm (A.setting.list A.setting.K (t,x)) (rows A f (t,x)) +
      torsionTerm (f x) (A.setting.list A.setting.torsionQ (t,x)) := by
  have hz := ClosedData.mem (p := (t.val,x)) t.property
  have hm := Massive.Commutator.block A.setting block₁ (Variation.fixed_smooth hf) hz
  dsimp only at hm
  rw [Variation.zero_gradient A hf t x,map_zero,sub_zero] at hm
  have hh := (coreShift_time A hf t x).derivWithin ((J).uniqueDiff t t.property)
  have hc := (D_time («J» := J)
    ((block₁.A.restrictScalars ℝ).contDiff.comp_contDiffOn (Variation.rows_smooth A hf)) hz)
    |>.add_const (Complex.I • f x)
  rw [Variation.strainTerm_eq,Variation.torsionTerm_eq,← map_add]
  exact hh.symm.trans ((hc.derivWithin ((J).uniqueDiff t t.property)).trans hm)

end Curvature.Optical.Bootstrap.GraphPair
