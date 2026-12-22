import Curvature.Optical.Bootstrap.GraphPair.Pairing.Bounds
import Curvature.Optical.Bootstrap.GraphSource.Paths

/-!
# Continuity of the transposed graph pairing

For step 3 of `st:fd113-1:graph-pair`, transpose the positive shift
on the dense physical H¹ range and multiply by the actual area density.
Continuity is in the norm of the space of functionals.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphPair

open Sharp (X Cutoff)
open Massive (W₁ block₁ Strong)
open Massive.Graph (Models)
open Sobolev (L2Class Hs)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s L : ℝ} (A : SmallFace C p K₀ h η s)
    (M : ∀ t, Models block₁ (A.family.slice t) L)

local notation "X₂" => L2Class 2 W₁
local notation "V" => Hs 1 2 W₁
local notation "P" => A.family.slice

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

theorem pivot_continuous {v : Time s → X₂} (hv : Continuous v) :
    Continuous (fun t => pivot A t (v t)) := by
  let g (z : PlaneEvent) := v (projIcc 0 s A.duration.le z.1) z.2
  have hg (t : Time s) (x : X) : g (t,x) = v t x := by
    simp only [g,projIcc_val]
  have hc : ClassicalPath (s := s) g :=
    ⟨v,hv,fun t => .of_forall fun x => (hg t x).symm⟩
  have hb (z : PlaneEvent) (hz : z ∈ Planar.strip s) : ‖A.setting.J z‖ ≤ 2 := by
    let t : Time s := ⟨z.1,hz.1⟩
    rw [Real.norm_of_nonneg (A.setting.J_pos hz).le]
    exact ((P t).J_range z.2).2
  obtain ⟨w,hw,he⟩ := hc.smul A.setting.J_smooth.continuousOn hb
  let D : X₂ →L[ℝ] V →L[ℝ] ℂ := (firstInner X₂).bilinearComp
    (ContinuousLinearMap.id ℝ _) ((Hs.physical zero_le_one).restrictScalars ℝ)
  refine (D.continuous.comp hw).congr fun t => ?_
  apply ContinuousLinearMap.ext
  intro φ
  change ⟪Hs.physical zero_le_one φ,w t⟫_ℂ = pivot A t (v t) φ
  rw [pivot_apply,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he t] with x hx
  rw [hx,hg,RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_real_right]

private theorem physical_dense (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] : Dense (range (Hs.physical (d := 2) (E := E) zero_le_one)) := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ (E := X) E 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  refine Dense.mono ?_ hd
  rintro _ ⟨φ,rfl⟩
  exact ⟨Hs.ofSchwartz 1 φ,Hs.physical_ofSchwartz _ _⟩

private def dualComplex (t : Time s) : X₂ →L[ℂ] V →L[ℝ] ℂ where
  toFun := dual A M t
  map_add' := map_add _
  map_smul' c z := by
    apply ContinuousLinearMap.ext
    intro φ
    rw [dual_apply,map_smul,inner_smul_right]
    rfl
  cont := (dual A M t).continuous

private theorem dual_strong : Strong (dualComplex A M) 6 := by
  refine Strong.of_dense (by norm_num)
    (fun t => ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (dual_le A M t))
    (physical_dense W₁) ?_
  rintro _ ⟨u,rfl⟩
  exact (pivot_continuous A ((shift_strong A M).continuous u)).congr fun t =>
    pivot_shift A M t u

theorem dual_joint :
    Continuous (fun u : Time s × X₂ => dual A M u.1 u.2) := by
  refine (dual_strong A M).joint.congr ?_
  intro u
  rfl

private theorem along {I E F : Type*} [TopologicalSpace I] [TopologicalSpace E]
    [TopologicalSpace F] (T : I → E → F) (hT : Continuous (fun x : I × E => T x.1 x.2))
    {v : I → E} (hv : Continuous v) : Continuous (fun t => T t (v t)) :=
  hT.comp (continuous_id.prodMk hv)

set_option maxHeartbeats 140000 in
theorem dual_continuous {v : Time s → X₂} (hv : Continuous v) :
    Continuous (fun t => dual A M t (v t)) :=
  along (fun t z => dual A M t z) (dual_joint A M) hv

end Curvature.Optical.Bootstrap.GraphPair
