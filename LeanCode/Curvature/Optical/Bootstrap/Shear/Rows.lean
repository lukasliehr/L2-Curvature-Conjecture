import Curvature.Optical.Bootstrap.Shear.Rows.Lists
import Curvature.Optical.Bootstrap.Resolvent.Summands.Second
import Curvature.Optical.Bootstrap.Energy.Derivatives
import Curvature.Optical.Hodge.Codazzi

/-!
# The real shear row and the trace part of the full gradient

For `st:fd112-2:shear`, evaluate weighted Codazzi on the parallel
frame at every time. Metric compatibility separates the derivative
of the trace, with one term from the expansion and one from the lapse.
The covariant time derivative is the ordinary weak derivative of the list.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Shear

open Sharp (X Cutoff slab)
open Sharp.Frame (ListSpace SlabField Smooth)
open Heat (Profiles)
open Heat.Parameter (Time)
open Tensor (oneFormEquiv)
open Massive.Correction.Bilinear (second_list)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {z : PlaneEvent}

local notation "e" => A.setting.e (Prod.fst z) (Prod.snd z)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem field_smooth : Smooth s A.H :=
  A.removed_smooth (CutTrace.chi_smooth A.setting) A.setting.τ_smooth

theorem smooth : ContDiffOn ℝ ∞ (A.setting.list A.H) (Planar.strip s) :=
  Massive.Commutator.list_smooth A.setting (field_smooth A)

theorem valid (x : PlaneEvent) (hx : x ∈ Planar.strip s) :
    A.setting.list A.H x ∈ Resolvent.second.valid :=
  (Resolvent.second_valid _).mpr (A.hats hx).1

theorem gradient_entry {F : SlabField 0 2} (hf : Smooth s F)
    (hz : z ∈ Planar.strip s) (i j k : Fin 2) :
    Resolvent.gradient A (A.setting.list F) z i ![j,k] =
      bilinear (A.setting.spatial (A.setting.n • F) hz.1 z.2 (e i)) (e j) (e k) := by
  let L := A.family.leaf ⟨z.1,hz.1⟩
  have hw : Smooth s (A.setting.n • F) := by
    intro I J
    simp only [Pi.smul_apply',map_smul,Pi.smul_apply,smul_eq_mul]
    exact A.setting.n_smooth.mul (hf I J)
  have he : A.setting.n • A.setting.list F = A.setting.list (A.setting.n • F) := by
    funext y
    simp only [Hodge.Setting.list,Pi.smul_apply',map_smul]
  have hd := congrArg (fun u : ListSpace 2 => u ![j,k])
    (L.spatial_apply (hw.slice hz.1) z.2 (e i))
  rw [Massive.stf_component] at hd
  rw [Resolvent.gradient,he]
  exact hd.symm

theorem gradient_eq (hz : z ∈ Planar.strip s) :
    Resolvent.gradient A (A.setting.list A.setting.χ) z = Resolvent.gradient A (A.setting.list A.H) z +
      insertTrace (tauDn A z) + insertTrace (A.setting.n z • A.setting.list A.w z) := by
  have he (j k) : A.setting.γ z (e j) (e k) = if j = k then 1 else 0 :=
    A.setting.ortho hz j k
  apply PiLp.ext
  intro i
  apply Low.pair_ext
  intro j k
  simp only [PiLp.add_apply,insertTrace_apply,PiLp.smul_apply,smul_eq_mul]
  rw [gradient_entry A (CutTrace.chi_smooth A.setting) hz,gradient_entry A (field_smooth A) hz]
  change bilinear (A.setting.spatial A.setting.K hz.1 z.2 (e i)) (e j) (e k) =
    bilinear (A.setting.spatial A.setting.weighted hz.1 z.2 (e i)) (e j) (e k) + _ + _
  rw [A.setting.spatial_weighted hz,trace_derivative A hz,he]
  ring

theorem divergence_eq (hz : z ∈ Planar.strip s) (j : Fin 2) :
    Resolvent.second.contract (Resolvent.gradient A (A.setting.list A.H) z) ![j] =
      A.setting.divergence A.setting.weighted hz.1 z.2 e (e j) := by
  rw [Resolvent.second_contract,Hodge.Geometry.divergence]
  exact Finset.sum_congr rfl fun i _ => gradient_entry A (field_smooth A) hz i i j

theorem source_entry (hz : z ∈ Planar.strip s) (i : Fin 2) :
    source A z ![i] = 1/2 * tauDn A z ![i] +
      oneFormEquiv X (A.setting.dot A.setting.K A.setting.zeta z) (e i) +
      A.setting.tr A.setting.K z * oneFormEquiv X (A.setting.kappaBar z) (e i) := by
  rw [source,A.setting.dot_K hz (A.setting.ortho hz),A.setting.tr_K hz]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Defect.contract_apply,
    Matrix.cons_val_zero,scale_apply,scalar_entry,second_list,CutTrace.second,one_entry]
  rw [mul_assoc]

theorem pointwise (hz : z ∈ Planar.strip s) :
    A.setting.list (A.setting.Dt A.setting.zeta) z =
      Resolvent.second.contract (Resolvent.gradient A (A.setting.list A.H) z) - source A z - remainder A z := by
  apply Resolvent.Columns.one_ext
  intro i
  have hc := (A.setting.codazzi hz (A.setting.ortho hz) (e i)).2
  rw [A.setting.torsionQ_apply,trace_derivative A hz] at hc
  rw [one_entry,PiLp.sub_apply,PiLp.sub_apply,divergence_eq A hz,source_entry A hz,remainder,
    PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul]
  linarith only [hc]

theorem equation :
    Hodge.WeakTime s (A.setting.list A.setting.zeta)
      (fun z => Resolvent.second.contract (Resolvent.gradient A (A.setting.list A.H) z) - source A z - remainder A z) := by
  have h := Energy.time_weak A.setting A.planar (fun _ _ => rfl) (fun _ _ => rfl)
    A.setting.zeta_smooth
  refine Sobolev.HasWeakDeriv.congr h EventuallyEq.rfl ?_
  rw [← Sharp.slab_open]
  exact (RaySup.mem_strip s).mono fun _ hz => pointwise A hz

end Curvature.Optical.Bootstrap.Shear
