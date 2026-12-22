import Curvature.Initial.PhysicalVelocity
import Curvature.Initial.SelectedSeed
import Curvature.Initial.CartesianBuffer
import Curvature.Initial.Cap.Outer.Frame
import Curvature.Initial.ShellComposition.Smooth

/-!
# Round slots and reflection

For `st:fd091-1:perturbation`, express each round jet through
order two by the directional derivatives of the radial extension.
Reflected sphere points have the same tangent plane. A frame
transported by this equality permits comparison of the ordered
squares before using frame invariance.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Initial.SelectedPerturbation
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field)
open CapArea (Frame frame)
open Inversion (Seed Sign p q)
open Optical.NormalData (plus minus signs)
open Sobolev (axis directional)
open Coercivity (radial jet square size)
open PhysicalVelocity (angular derivative correction)
open FIO.Coercivity (AnnularBound)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {g h : Field} {u : Seed} {w : Sphere} {x : Space} {σ : Sign}
    {j n : ℕ} {a b C K ε : ℝ} {f : Sphere → ℝ}
local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

def Regular (f : Sphere → ℝ) :=
  ContDiffOn ℝ ∞ (f ∘ radial) ({0} : Set Space)ᶜ

def test (f : Sphere → ℝ) (b : Frame w) (t : Fin j → Fin 2) :=
  jet f j w.val (fun i => (b (t i)).val)

theorem regular (hf : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ f) : Regular f :=
  contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn Cap.Outer.smooth_radial)

theorem test_eq (hf : Regular f) (b : Frame w) (t : Fin j → Fin 2) (hj : j ≤ 2) :
    test f b t =
      directional ((List.ofFn t).map (Cap.Outer.angleSlot b)) (f ∘ radial) w.val := by
  have hh := ContDiffOn.contDiffAt hf (isClosed_singleton.isOpen_compl.mem_nhds
    (show w.val ∈ ({0} : Set Space)ᶜ from ne_zero_of_mem_unit_sphere w))
  interval_cases j
  · rw [test,Coercivity.jet_zero,List.ofFn_zero,List.map_nil,directional,
      Function.comp_apply,Coercivity.radial_unit]
  · rw [test,Coercivity.jet_first,List.ofFn_succ,List.ofFn_zero]
    rfl
  have he : (fun i => (b (t i)).val) = ![(b (t 0)).val,(b (t 1)).val] := by
    funext l
    fin_cases l <;> rfl
  have hd := (hh.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hz := Cap.Outer.radial_zero (w := w) (f := f) (hh.differentiableAt (by simp))
  change fderiv ℝ (Coercivity.ext f) w.val w.val = 0 at hz
  rw [test,he,Coercivity.jet_second (hf := (show ContDiffAt ℝ 2 (Coercivity.ext f) w.val from
      hh.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))),
    map_smul,hz,smul_zero,sub_zero,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
  exact (DFunLike.congr_fun (Chart.hasFDerivAt_eval hd.hasFDerivAt (b (t 1)).val).fderiv
    (b (t 0)).val).symm

def reflect (f : Sphere → ℝ) (z : Sphere) := -f (-z)

theorem reflected (hf : Regular f) : Regular (reflect f) := by
  have ho : IsOpen ({0} : Set Space)ᶜ := isClosed_singleton.isOpen_compl
  refine (ContDiffOn.neg (ContDiffOn.comp hf (f := fun z : Space => -z)
    contDiffOn_id.neg (s := ({0} : Set Space)ᶜ) (fun _ hz => neg_ne_zero.mpr hz))).congr ?_
  intro z hz
  simp only [reflect,Function.comp_apply,SignedChart.radial_neg (show z ≠ 0 from hz)]

theorem reflected_dir (hf : Regular f) (l : List Space) (hx : x ≠ 0) :
    directional l (reflect f ∘ radial) x =
      (-1:ℝ)^(l.length+1) * directional l (f ∘ radial) (-x) := by
  induction l generalizing x with
  | nil => simp [directional,reflect,SignedChart.radial_neg hx]
  | cons i l ih =>
    let F := directional l (f ∘ radial)
    have ho : IsOpen ({0} : Set Space)ᶜ := isClosed_singleton.isOpen_compl
    have hs : ContDiffOn ℝ ∞ F ({0} : Set Space)ᶜ := by
      exact ShellComposition.directional_smooth ho hf _
    have hd := (hs.contDiffAt (ho.mem_nhds (show -x ∈ ({0} : Set Space)ᶜ from
      neg_ne_zero.mpr hx))).differentiableAt (by simp)
    have he : directional l (reflect f ∘ radial) =ᶠ[𝓝 x]
        fun y => (-1:ℝ)^(l.length+1) * F (-y) :=
      (continuousAt_id.eventually_ne hx).mono fun _ hy => ih hy
    have hc := hd.hasFDerivAt.comp (f := fun z : Space => -z) x (hasFDerivAt_id x).neg
    change fderiv ℝ (directional l (reflect f ∘ radial)) x i =
      (-1:ℝ)^(l.length+1+1) * fderiv ℝ F (-x) i
    rw [he.fderiv_eq,pow_succ (-1:ℝ) (l.length+1)]
    have hh := DFunLike.congr_fun (hc.const_mul ((-1:ℝ)^(l.length+1))).fderiv i
    refine hh.trans ?_
    simp only [F,_root_.smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
      _root_.neg_apply,ContinuousLinearMap.id_apply,map_neg]
    ring

end Curvature.Initial.SelectedPerturbation
